-- Prove2me | Theorems.hex_8a.hex_44.Thm_GlobalTheory_LieAway_pushR_smul
-- name    : GlobalTheory.LieAway.pushR_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:52:47.503353+00:00
-- url     : https://prove2.me/theorems/8a44fb67-87a8-4cbc-99ad-51169dae086a
-- title:
--   Lie Away: push R smul
-- statement:
--   The Lie Away construction uses the push R smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L80-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean#L80-L85

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieAway
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (r : R)
variable {O O' : Type} [CommRing O] [CommRing O'] [IsCommMonObj G] (a : OAct O G)
  (a' : OAct O' (Chart.Gs G r))

theorem GlobalTheory.LieAway.pushR_smul (c : Localization.Away r) (y : GlobalTheory.Serre.Lie a') :
    Chart.pushR G (c • y).hom = Chart.spMap (Chart.scaleS (S := R) c) ≫ Chart.pushR G y.hom := by sorry
