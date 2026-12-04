-- Prove2me | Theorems.hex_86.hex_0d.Thm_GlobalTheory_IwLevel_KerDet_one_left
-- name    : GlobalTheory.IwLevel.KerDet.one_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T05:51:25.688877+00:00
-- url     : https://prove2.me/theorems/860daf5b-d47c-58d4-8e89-c92809255221
-- title:
--   Ker Det: one left
-- statement:
--   The Ker Det construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerEqOfPointsOfGerm.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerEqOfPointsOfGerm.lean#L80-L81

import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_JetGlue
import Definitions.hex_41.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqOfPointsOfGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
open GlobalTheory GlobalTheory.IwLevel GlobalTheory.IwLevel.KerDet
variable {k : Type} [Field k]

theorem GlobalTheory.IwLevel.KerDet.one_left {A T : Over (Sp k)} [GrpObj A] : (1 : T ⟶ A).left = T.hom ≫ (η[A]).left := by sorry
