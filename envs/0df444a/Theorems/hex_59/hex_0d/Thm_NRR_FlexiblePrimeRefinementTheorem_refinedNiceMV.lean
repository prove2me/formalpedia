-- Prove2me | Theorems.hex_59.hex_0d.Thm_NRR_FlexiblePrimeRefinementTheorem_refinedNiceMV
-- name    : NRR.FlexiblePrimeRefinementTheorem.refinedNiceMV
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:34:02.587531+00:00
-- url     : https://prove2.me/theorems/590d8328-3519-511b-96e8-c7cca5aa59a6
-- title:
--   Flexible Prime Refinement Theorem: refined Nice MV
-- statement:
--   A flexible step yields the next nice multivalued function and its complete partition decoder.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/FlexibleCore.lean#L37-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeRefinement/FlexibleCore.lean#L37-L53

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_61.hex_af.Def_NRR_PrimeRefinement_FlexibleCore
set_option autoImplicit true
open NRR
open Geometry
variable {p : Nat}
variable {K : Geometry.ConvexBody Plane} {A : Real}
open NRR.FlexiblePrimeRefinementTheorem

theorem NRR.FlexiblePrimeRefinementTheorem.refinedNiceMV
    (H : FlexiblePrimeRefinementTheorem)
    (p : Nat) (hp : Nat.Prime p)
    (K : Geometry.ConvexBody Plane) (A : Real) (hA : 0 < A)
    [Nonempty (BodySpace K A)]
    (phi : NiceMV (BodySpace K (A / (p : Real)))) :
    ∃ psi : NiceMV (BodySpace K A),
      ∀ C : BodySpace K A, ∀ y : SignedInterval,
        psi.Zero C y →
          ∃ (M : PrimeConfigurationModel hp) (x : M.Point),
            ∃ W : EMP.VariableBody.Witness M.sites hA hp.pos (C, x),
              ∀ i : Fin p, phi.Zero (W.child i) y := by sorry
