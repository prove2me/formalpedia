-- Prove2me | Theorems.hex_78.hex_1d.Thm_TomamichelThesis_AEP_theorem_6_4
-- name    : TomamichelThesis.AEP.theorem_6_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:26.616616+00:00
-- url     : https://prove2.me/theorems/781d1b96-0a42-54b4-a199-dae809c37fe8
-- title:
--   Theorem 6.4 — finite-copy quantum AEP: $\frac1nS^\varepsilon_{\min}(\rho^{\otimes n}\|\sigma^{\otimes n})\ge S(\rho\|\sigma)-4\log\upsilon\sqrt{g(\varepsilon)}/\sqrt n$ for $n\ge\frac85g(\varepsilon)$
-- statement:
--   Let $\rho\in\mathcal S_=(\mathcal H)$, $\sigma\in\mathcal P(\mathcal H)$ (any positive semi-definite operator), $0<\varepsilon<1$ and $\upsilon=\Upsilon(\rho\|\sigma)$. Then, for any $n\ge\frac85g(\varepsilon)$, the i.i.d. operators $\rho^{\otimes n}$ and $\sigma^{\otimes n}$ satisfy $\frac1nS^\varepsilon_{\min}(\rho^{\otimes n}\|\sigma^{\otimes n})\ge S(\rho\|\sigma)-\frac{\delta(\varepsilon,\upsilon)}{\sqrt n}$, where $\delta(\varepsilon,\upsilon)=4\log\upsilon\sqrt{g(\varepsilon)}$ and $g(\varepsilon)=-\log(1-\sqrt{1-\varepsilon^2})$ (binary logarithms; $S(\rho\|\sigma)=\operatorname{tr}\rho(\log\sigma-\log\rho)$).
--
--   Differences from the source:
--   - reading: "for any n ≥ (8/5) g(ε)" with n the number of copies → n : ℕ with (8/5)·g(ε) ≤ n (so n ≥ 1 since g(ε) > 0); reason: the source threshold is real-valued; n is a natural number of copies
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: υ = Υ(ρ‖σ) ∈ [1, ∞], δ(ε,υ)/√n → upsilon in EReal; δ/√n as delta ε υ * (1/√n : ℝ); when supp ρ ⊄ supp σ, υ = ⊤ and S(ρ‖σ) = ⊥, so ⊥ − ⊤ = ⊥ and the bound is trivial; reason: the thesis: if the α-entropy diverges the inequality holds trivially (p. 96); no other instance has υ = ∞ for normalized ρ
--   - encoding: generalized fidelity F(ρ,τ) as the supremum over embeddings (Definition 3.2) → genFidelity ρ τ = ‖√ρ√τ‖₁ + √((1 − tr ρ)(1 − tr τ)), the closed form of Lemma 3.1; reason: Lemma 3.1 (p. 49) shows the two agree on S≤(H); a supremum over all embeddings is not expressible without quantifying over universes
--   - encoding: max over the compact ε-ball (6.11) / Definition 5.2 → sSup (sInf for H^ε_max) over the ball in EReal; reason: the thesis notes the extrema are attained (compactness, p. 74), so max = sup and min = inf; the statements are one-sided bounds
--   - encoding: i.i.d. operators ρ^{⊗n}, σ^{⊗n} on H^{⊗n} → tensorPow ρ n indexed by Fin n → ι, (ρ^{⊗n})_{x,y} = ∏ᵢ ρ_{xᵢ,yᵢ}; reason: the n-fold Kronecker power; same operator
-- source:
--   arXiv:1203.2142v2, Theorem 6.4, p. 99

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Theorem 6.4** (Tomamichel, arXiv:1203.2142v2, p. 99, PDF 105). Let `ρ ∈ S=(H)`,
`σ ∈ P(H)`, `0 < ε < 1` and `υ = Υ(ρ‖σ)`. Then, for any `n ≥ (8/5) g(ε)`, the i.i.d.
operators `ρ^{⊗n}` and `σ^{⊗n}` satisfy
`(1/n) S^ε_min(ρ^{⊗n}‖σ^{⊗n}) ≥ S(ρ‖σ) − δ(ε, υ)/√n`, where `δ(ε, υ) = 4 log υ √g(ε)` and
`g(ε) = −log(1 − √(1 − ε²))`.

Entropies are in `EReal` with the thesis's sign `S(A‖B) = tr A(log B − log A)`. When
`supp ρ ⊄ supp σ`, `S(ρ‖σ) = −∞` and `υ = +∞`, and the bound is trivial (`−∞ − (+∞) = −∞`).
`n ≥ (8/5) g(ε) > 0` forces `n ≥ 1`. -/
theorem theorem_6_4 {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (hσ : σ.PosSemidef)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) (hn : (8 / 5 : ℝ) * gfun ε ≤ n) :
    relEnt ρ σ - delta ε (upsilon ρ σ) * (((1 / Real.sqrt n : ℝ)) : EReal) ≤
      (((1 / n : ℝ)) : EReal) * smoothRelMin ε (tensorPow ρ n) (tensorPow σ n) := by sorry

end TomamichelThesis.AEP
