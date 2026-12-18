-- Prove2me | Theorems.hex_89.hex_6f.Thm_IncompatRoI_corollary_1
-- name    : IncompatRoI.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:18.378571+00:00
-- url     : https://prove2.me/theorems/896fe768-3942-5633-b1d4-421a63f948d9
-- title:
--   Corollary 1 — information–disturbance tradeoff $2(\sqrt{I(E)+1}-1)^2/(d-1)\le\delta(\Lambda^E)$
-- statement:
--   Let $E^X\in\mathcal M(A)$ be a POVM, $\Lambda^E\in\mathcal C(A\to B)$ an $E^X$-channel, and $d=\dim\mathcal H_A\ge2$. Then
--   $$\frac{2\big(\sqrt{I(E^X)+1}-1\big)^2}{d-1}\le\delta(\Lambda^E).$$
--
--   Any measurement process realizing $E$ disturbs the system by at least an amount fixed by the informativeness of $E$.
--
--   Differences from the source:
--   - encoding: E-channel: an instrument with I^{x†}(1_B) = E^x → `ChannelPOVMCompatible`: CP maps I^x with Σ_x I^x = Λ, Σ_x I^x trace preserving, and Tr I^x(ρ) = Tr[E^x ρ] for all ρ; reason: equivalent by the definition of the Hilbert–Schmidt adjoint, E^x being Hermitian
--   - encoding: I and δ defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Corollary 1, p. 8

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Corollary 1**, p. 8 (Eq. (10)). For `d = dim H_A ≥ 2`, a POVM `E^X` on
`A` and every `E^X`-channel `Λ ∈ C(A → B)`: `2 (√(I(E) + 1) - 1)² / (d - 1) ≤ δ(Λ)`. -/
theorem corollary_1 {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] (hd : 2 ≤ Fintype.card A)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E)
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΛE : ChannelPOVMCompatible Λ E) :
    2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      disturbance Λ := by sorry

end IncompatRoI
