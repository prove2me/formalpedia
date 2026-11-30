-- Prove2me | Theorems.hex_83.hex_0d.Thm_GlobalTheory_T_unitTensorStructureMap_flat_projective_univClosed
-- name    : GlobalTheory.T.unitTensorStructureMap_flat_projective_univClosed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:13:11.263137+00:00
-- url     : https://prove2.me/theorems/830d6568-c739-539f-9bb5-71a345254987
-- title:
--   T: unit Tensor Structure Map flat projective univ Closed
-- statement:
--   The T construction uses the unit Tensor Structure Map flat projective univ Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitTensorStructureMapFlatProjectiveUnivClosedStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitTensorStructureMapFlatProjectiveUnivClosedStatement.lean#L11-L12

import Mathlib
import Definitions.hex_a9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitTensorStructureMapFlatProjectiveUnivClosed
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_a9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitTensorStructureMapFlatProjectiveUnivClosedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitTensorStructureMap_flat_projective_univClosed : ∀ (Rg : Type) [CommRing Rg] (A : Over (Sp Rg)) [GrpObj A] (L : LB A.left), IsAbelianScheme A → L.IsLB → RelAmple A L → Flat (GlobalTheory.HomFixUniv.fA A) ∧ GlobalTheory.AbLaw.IsProjBy (GlobalTheory.HomFixUniv.fA A) ∧ UniversallyClosed (GlobalTheory.HomFixUniv.fA A) := by sorry
