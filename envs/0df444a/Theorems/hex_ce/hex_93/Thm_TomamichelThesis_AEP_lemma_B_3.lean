-- Prove2me | Theorems.hex_ce.hex_93.Thm_TomamichelThesis_AEP_lemma_B_3
-- name    : TomamichelThesis.AEP.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:34:53.632388+00:00
-- url     : https://prove2.me/theorems/ce9372c5-47f1-5a85-bc0a-c4c36640e0c6
-- title:
--   Lemma B.3 — $S_\alpha(\rho\|\sigma)$ is non-increasing in $\alpha\ge0$
-- statement:
--   Let $\alpha\ge\beta\ge0$ and let $\rho\in\mathcal S_=(\mathcal H)$, $\sigma\in\mathcal P(\mathcal H)$ with $\operatorname{supp}\{\rho\}\subseteq\operatorname{supp}\{\sigma\}$. Then $S_\alpha(\rho\|\sigma)\le S_\beta(\rho\|\sigma)$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: S(A‖B) = tr A(log B − log A) (thesis sign, minus the conventional relative entropy), binary log → relEnt / renyi / relMin defined with the thesis sign and Real.logb 2; reason: the thesis convention (6.8)-(6.10), restated literally; no change of instance
--   - encoding: entropies with values in [−∞, +∞] (S_α = −∞ when the limit of Def. 6.1 diverges) → EReal-valued entropies; relEnt and renyi (α > 1) are ⊥ when supp ρ ⊄ supp σ, log₂ 0 = ⊥; reason: the values of the limits of Definition 6.1 (p. 93, p. 96 case (1)); same instances
--   - encoding: S_0, S_1 as the continuous extensions of (6.9) → renyi 0 = log tr(Π_ρ σ), renyi 1 = relEnt; reason: the values of the limits α → 0 and α → 1 (tr ρ = 1)
-- source:
--   arXiv:1203.2142v2, Lemma B.3, p. 161

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.3** (Tomamichel, arXiv:1203.2142v2, p. 161, PDF 167). Let `α ≥ β ≥ 0` and let
`ρ ∈ S=(H)`, `σ ∈ P(H)` with `supp{ρ} ⊆ supp{σ}`. Then `S_α(ρ‖σ) ≤ S_β(ρ‖σ)`. -/
theorem lemma_B_3 {ι : Type} [Fintype ι] [DecidableEq ι]
    (α β : ℝ) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (ρ σ : Matrix ι ι ℂ) (hρ : TomamichelThesis.PurDist.IsNormalized ρ) (hσ : σ.PosSemidef) (hsupp : SuppLE ρ σ) :
    renyi α ρ σ ≤ renyi β ρ σ := by sorry

end TomamichelThesis.AEP
