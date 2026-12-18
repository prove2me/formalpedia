-- Prove2me | Theorems.hex_a0.hex_32.Thm_IncompatRoI_theorem_2
-- name    : IncompatRoI.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:45.119408+00:00
-- url     : https://prove2.me/theorems/a0327970-b509-5b84-a72c-65b557b036f7
-- title:
--   Theorem 2 — measurement uncertainty relation $2R(E,F)\le\epsilon(E,G^{(1)})+\epsilon(F,G^{(2)})$
-- statement:
--   Let $E^X,F^Y\in\mathcal M(A)$ be POVMs. For any approximate joint POVM $G^{XY}\in\mathcal M(A)$ with marginals $G^{(1)x}=\sum_yG^{xy}$ and $G^{(2)y}=\sum_xG^{xy}$,
--   $$2R(E^X,F^Y)\le\epsilon(E^X,G^{(1)X})+\epsilon(F^Y,G^{(2)Y}),$$
--   where $R(E,F)$ is the RoI of POVMs (Eq. (2)) and $\epsilon(E,G)=\sum_x\|E^x-G^x\|$.
--
--   This is an error–error uncertainty relation in which the constant is the robustness of incompatibility of the two target measurements.
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
--   - encoding: R defined as a minimum → the real `sInf` of the same feasible set; reason: the feasible sets are nonempty and bounded below by 0, so `sInf` is the minimum value; attainment is not asserted
-- source:
--   arXiv:2605.11924v3, Theorem 2, p. 7

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Theorem 2**, p. 7. For POVMs `E^X, F^Y` on `A` and every approximate
joint POVM `G^{XY}` with marginals `G^{(1)x} = Σ_y G^{xy}`, `G^{(2)y} = Σ_x G^{xy}`:
`2 R(E, F) ≤ ϵ(E, G^{(1)}) + ϵ(F, G^{(2)})`. -/
theorem theorem_2 {A X Y : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [Fintype Y]
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F)
    (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    2 * RoIPOVM E F ≤
      povmError E (fun x => ∑ y, G (x, y)) + povmError F (fun y => ∑ x, G (x, y)) := by sorry

end IncompatRoI
