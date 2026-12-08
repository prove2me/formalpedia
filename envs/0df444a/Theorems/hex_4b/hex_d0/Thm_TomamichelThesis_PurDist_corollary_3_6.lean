-- Prove2me | Theorems.hex_4b.hex_d0.Thm_TomamichelThesis_PurDist_corollary_3_6
-- name    : TomamichelThesis.PurDist.corollary_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:20.34685+00:00
-- url     : https://prove2.me/theorems/4bd05104-9a40-5bce-86c3-98fde88466d9
-- title:
--   Corollary 3.6 — every extension $\bar\rho$ of $\rho$ has an extension $\bar\tau$ of $\tau$ on the same space with $P(\bar\rho,\bar\tau)=P(\rho,\tau)$
-- statement:
--   Let $\rho,\tau\in\mathcal S_\le(\mathcal H)$ and let $\bar\rho\in\mathcal S_\le(\mathcal H\otimes\mathcal H')$ be an extension of $\rho$, i.e. $\operatorname{tr}_{\mathcal H'}\bar\rho=\rho$, where $\mathcal H'$ is any finite-dimensional Hilbert space. Then there is an extension $\bar\tau\in\mathcal S_\le(\mathcal H\otimes\mathcal H')$ of $\tau$, on the same space $\mathcal H\otimes\mathcal H'$, with
--   $$P(\rho,\tau)=P(\bar\rho,\bar\tau).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ (Section 3.2, p. 47; Section 2.2, p. 34); S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1} (p. 35) → H = ℂ^n, H′ = ℂ^m for finite index types n, m; H ⊗ H′ = ℂ^(n × m); operators are complex matrices; ρ ∈ S≤(H) is IsSubNormalized ρ (PosSemidef, 0 < Re tr ρ ≤ 1); √· and ‖·‖₁ by the continuous functional calculus; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n and the trace of a positive operator is real; same instances
-- source:
--   arXiv:1203.2142v2, Corollary 3.6, p. 52

import Mathlib
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
import Definitions.hex_fb.hex_ac.Def_TomamichelThesis_PurDist_partialTrace
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Corollary 3.6**, Tomamichel, arXiv:1203.2142v2, p. 52. Let `ρ, τ ∈ S≤(H)` and
`ρ̄ ∈ S≤(H ⊗ H′)` an extension of `ρ` (`tr_{H′} ρ̄ = ρ`). Then there is an extension
`τ̄ ∈ S≤(H ⊗ H′)` of `τ`, on the same space `H ⊗ H′`, with `P(ρ, τ) = P(ρ̄, τ̄)`.
`H = ℂ^n`, `H′ = ℂ^m` for arbitrary finite index types `n, m`. -/
theorem corollary_3_6 {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ρ τ : Matrix n n ℂ) (hρ : IsSubNormalized ρ) (hτ : IsSubNormalized τ)
    (ρb : Matrix (n × m) (n × m) ℂ) (hρb : IsSubNormalized ρb) (hext : partialTrace ρb = ρ) :
    ∃ τb : Matrix (n × m) (n × m) ℂ, IsSubNormalized τb ∧ partialTrace τb = τ ∧
      TomamichelThesis.Smooth.purifiedDist ρ τ = TomamichelThesis.Smooth.purifiedDist ρb τb := by sorry

end TomamichelThesis.PurDist
