-- Prove2me | Theorems.hex_6c.hex_15.Thm_TomamichelThesis_AEP_proposition_6_2
-- name    : TomamichelThesis.AEP.proposition_6_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:26.717468+00:00
-- url     : https://prove2.me/theorems/6c155b53-b92b-5ae2-b411-2b70128dfd5d
-- title:
--   Proposition 6.2 — $S^\varepsilon_{\min}(\rho\|\sigma)\ge S_\alpha(\rho\|\sigma)-g(\varepsilon)/(\alpha-1)$ for $\alpha\in(1,2]$
-- statement:
--   Let $\rho\in\mathcal S_\le(\mathcal H)$, $\sigma\in\mathcal P(\mathcal H)$, $0<\varepsilon<1$ and $\alpha\in(1,2]$. Then $S^\varepsilon_{\min}(\rho\|\sigma)\ge S_\alpha(\rho\|\sigma)-\frac{g(\varepsilon)}{\alpha-1}$ with $g(\varepsilon)=\log\frac1{1-\sqrt{1-\varepsilon^2}}$ (binary log) (6.13).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: generalized fidelity F(ρ,τ) as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); a supremum over all embeddings is not expressible without quantifying over universes
--   - encoding: max over the compact ε-ball (6.11) / Definition 5.2 → sSup (sInf for H^ε_max) over the ball in EReal; reason: the thesis notes the extrema are attained (compactness, p. 74), so max = sup and min = inf; the statements are one-sided bounds
--   - generalization: B^ε(ρ) defined for 0 ≤ ε < √tr ρ (Definition 5.1) → ball ρ ε = {τ ∈ S≤ : P(τ,ρ) ≤ ε} for every ε, so the statement also covers ε ≥ √tr ρ; reason: for ε < √tr ρ it is the source statement; beyond that the ball is larger and the claimed lower bound still holds (the proof constructs a point of the ball with P ≤ ε; for ε > √tr ρ the smooth entropy is +∞ unless σ = 0)
-- source:
--   arXiv:1203.2142v2, Proposition 6.2, p. 95

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Proposition 6.2** (Tomamichel, arXiv:1203.2142v2, Eq. (6.13), p. 95, PDF 101). Let
`ρ ∈ S≤(H)`, `σ ∈ P(H)`, `0 < ε < 1` and `α ∈ (1, 2]`. Then
`S^ε_min(ρ‖σ) ≥ S_α(ρ‖σ) − g(ε)/(α − 1)`, where `g(ε) = log 1/(1 − √(1 − ε²))`.

The ε-ball is the set of Definition 5.1 for every `ε`, including `ε ≥ √tr ρ`. -/
theorem proposition_6_2 {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.MinMax.IsSubnormalized ρ) (hσ : σ.PosSemidef)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (α : ℝ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    renyi α ρ σ - (((gfun ε / (α - 1) : ℝ)) : EReal) ≤ smoothRelMin ε ρ σ := by sorry

end TomamichelThesis.AEP
