-- Prove2me | Theorems.hex_80.hex_40.Thm_GlobalTheory_FlatCM_PlaceShiftModel_det_ne_zero
-- name    : GlobalTheory.FlatCM.PlaceShiftModel.det_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:16.629154+00:00
-- url     : https://prove2.me/theorems/8040b6d5-db69-5484-ab12-8fca0cfd66b9
-- title:
--   Place Shift Model: det ne zero
-- statement:
--   The Place Shift Model construction uses the det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L12-L17

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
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
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.PlaceShiftModel
open NumberField IsDedekindDomain GlobalTheory.CompHt GlobalTheory.HTLat

theorem GlobalTheory.FlatCM.PlaceShiftModel.det_ne_zero {O C U : Type} [CommRing O] [Field C] [Algebra O C] [AddCommGroup U] [Module C U] [Module O U]
    [IsScalarTower O C U] {n : ℕ} {La : Submodule O U} {b : Fin n → U} {g : Matrix (Fin n) (Fin n) C}
    (h : IsLatBasis C La fun i => ∑ j, g i j • b j) : g.det ≠ 0 := by sorry
