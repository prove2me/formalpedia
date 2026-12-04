-- Prove2me | Theorems.hex_ac.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_segre_toSpecBase
-- name    : GroundTheory.Arith.SchemeCoh.ProjSpace.segre_toSpecBase
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:49.458726+00:00
-- url     : https://prove2.me/theorems/ac1256ca-ea09-5471-9f12-d29fb0d96808
-- title:
--   Proj Space: segre to Spec Base
-- statement:
--   The Proj Space construction uses the segre to Spec Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L238-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/SegreGlue.lean#L238-L250

import Mathlib
import Definitions.hex_c7.hex_10.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjSpaceHom
import Definitions.hex_b9.hex_e0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SegreGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization MvPolynomial
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable (A : Type u) [CommRing A] (n m : ℕ)
variable {n m}
variable {A}
variable (A)
variable (n m)

theorem GroundTheory.Arith.SchemeCoh.ProjSpace.segre_toSpecBase :
    segre A n m ≫ toSpecBase A (n * m + n + m) =
      pullback.fst (toSpecBase A n) (toSpecBase A m) ≫ toSpecBase A n := by sorry
