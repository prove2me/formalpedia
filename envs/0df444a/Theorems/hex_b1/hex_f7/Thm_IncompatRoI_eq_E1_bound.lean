-- Prove2me | Theorems.hex_b1.hex_f7.Thm_IncompatRoI_eq_E1_bound
-- name    : IncompatRoI.eq_E1_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:42.192628+00:00
-- url     : https://prove2.me/theorems/b1f7924f-f937-54aa-8e6a-b9a22a8fa354
-- title:
--   App. E.1 — $\|\Gamma^E-\Gamma^G\|_\diamond\le\sum_x\|E^x-G^x\|$
-- statement:
--   Let $E^X$ and $G^X$ be POVMs on $A$ with the same finite outcome set $X$, and $\Gamma^E,\Gamma^G$ their measurement channels. Then
--   $$\|\Gamma^{E}-\Gamma^{G}\|_\diamond\le\sum_{x\in X}\|E^x-G^x\|,$$
--   with the operator norm on the right.
--
--   Combined with Theorem 1 this converts the diamond-norm error of measurement channels into the POVM error $\epsilon$ (Theorem 2).
--
--   Differences from the source:
--   - encoding: a quantum system with a finite-dimensional Hilbert space → a finite type `A` (the standard basis of ℂ^A) with `[Nonempty A]`; reason: excludes only the zero space, on which no state exists
-- source:
--   arXiv:2605.11924v3, Appendix E.1, diamond-norm bound for measurement channels, p. 28

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

/-- arXiv:2605.11924v3, **Appendix E.1, diamond-norm bound for measurement channels**, p. 28.
For POVMs `E^X, G^X` on `A` with the same outcome set: `‖Γ^E - Γ^G‖⋄ ≤ Σ_x ‖E^x - G^x‖`. -/
theorem eq_E1_bound {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [DecidableEq X] (E G : X → Matrix A A ℂ) (hE : IsPOVM E) (hG : IsPOVM G) :
    diamondNorm (measChannel E - measChannel G) ≤ ∑ x, opNorm (E x - G x) := by sorry

end IncompatRoI
