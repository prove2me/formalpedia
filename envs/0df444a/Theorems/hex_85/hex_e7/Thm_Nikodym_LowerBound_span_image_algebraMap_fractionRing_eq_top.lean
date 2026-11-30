-- Prove2me | Theorems.hex_85.hex_e7.Thm_Nikodym_LowerBound_span_image_algebraMap_fractionRing_eq_top
-- name    : Nikodym.LowerBound.span_image_algebraMap_fractionRing_eq_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:03:53.005052+00:00
-- url     : https://prove2.me/theorems/85e70ec2-a77b-5baa-af30-1c8d9f54251c
-- title:
--   Lower Bound: span image algebra Map fraction Ring eq top
-- statement:
--   Blueprint A06′: **a finite spanning set of `R` over `S` spans `Frac R` over `Frac S`.** The
--   `Frac S`-span `V` of the image of `T` contains the image of `R`, is closed under multiplication,
--   hence is a finite-dimensional subalgebra of the field `Frac R`, hence a field, hence contains the
--   inverses of the images of nonzero elements of `R`, hence everything.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L72-L132
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L72-L132

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra

theorem Nikodym.LowerBound.span_image_algebraMap_fractionRing_eq_top {T : Set R} (hT : T.Finite)
    (hspan : Submodule.span S T = ⊤) :
    Submodule.span (FractionRing S) (algebraMap R (FractionRing R) '' T) = ⊤ := by sorry
