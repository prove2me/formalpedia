-- Prove2me | Theorems.hex_8a.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_mulVec_insertNth_ne_zero_553fefede537
-- name    : P2M_GroundTheory_Heights__Heights_SheetFormComparison_mulVec_insertNth_ne_zero_553fefede537
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:24.632211+00:00
-- url     : https://prove2.me/theorems/8a9dafc5-bbdf-5cb1-9e55-267ccb9b2e00
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Form Comparison mul Vec insert Nth ne zero 553fefede537: P2 M Ground Theory Heights  Heights Sheet Form Comparison mul Vec insert Nth ne zero 553fefede537
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Form Comparison mul Vec insert Nth ne zero 553fefede537 construction uses the P2 M Ground Theory Heights  Heights Sheet Form Comparison mul Vec insert Nth ne zero 553fefede537 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L105-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L105-L112

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison

theorem P2M_GroundTheory_Heights__Heights_SheetFormComparison_mulVec_insertNth_ne_zero_553fefede537 {N : ℕ} {T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hT : IsUnit T.det)
    (i : Fin (N + 1)) (z : Fin N → ℂ) : T *ᵥ (Fin.insertNth i (1 : ℂ) z : Fin (N + 1) → ℂ) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetFormComparison».«mulVec_insertNth_ne_zero» := P2M_GroundTheory_Heights__Heights_SheetFormComparison_mulVec_insertNth_ne_zero_553fefede537
