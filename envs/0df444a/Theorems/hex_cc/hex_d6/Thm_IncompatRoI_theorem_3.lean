-- Prove2me | Theorems.hex_cc.hex_d6.Thm_IncompatRoI_theorem_3
-- name    : IncompatRoI.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:38:15.27808+00:00
-- url     : https://prove2.me/theorems/ccd620c8-ce17-565b-8c21-937da69dcc1c
-- title:
--   Theorem 3 — information–error–disturbance tradeoff
-- statement:
--   Let $E^X,K^X\in\mathcal M(A)$ be POVMs with the same outcome set, $d=\dim\mathcal H_A\ge2$, and let $\Lambda^K\in\mathcal C(A\to B)$ be any $K^X$-channel, with $B$ an arbitrary finite-dimensional system. Then
--   $$\frac{2\big(\sqrt{I(E^X)+1}-1\big)^2}{d-1}\le\epsilon(E^X,K^X)+\delta(\Lambda^K),\qquad \delta(\Lambda^K)=\inf_{\mathcal R\in\mathcal C(B\to A)}\|\mathcal R\circ\Lambda^K-\mathrm{id}_A\|_\diamond.$$
--
--   Approximating an informative measurement forces a tradeoff between the error of the implemented POVM and the irreversible disturbance of the system.
--
--   Differences from the source:
--   - encoding: E-channel: an instrument with I^{x†}(1_B) = E^x → `ChannelPOVMCompatible`: CP maps I^x with Σ_x I^x = Λ, Σ_x I^x trace preserving, and Tr I^x(ρ) = Tr[E^x ρ] for all ρ; reason: equivalent by the definition of the Hilbert–Schmidt adjoint, E^x being Hermitian
--   - encoding: I and δ defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Theorem 3, p. 8

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Theorem 3**, p. 8 (Eq. (8)). For `d = dim H_A ≥ 2`, POVMs `E^X, K^X` on
`A` and every `K^X`-channel `Λ ∈ C(A → B)`:
`2 (√(I(E) + 1) - 1)² / (d - 1) ≤ ϵ(E, K) + δ(Λ)`. -/
theorem theorem_3 {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] (hd : 2 ≤ Fintype.card A)
    (E K : X → Matrix A A ℂ) (hE : IsPOVM E) (hK : IsPOVM K)
    (Λ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsChannel Λ) (hΛK : ChannelPOVMCompatible Λ K) :
    2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      povmError E K + disturbance Λ := by sorry

end IncompatRoI
