-- Prove2me | Theorems.hex_cf.hex_ae.Thm_GlobalTheory_TruncCoord_truncCoord_apply
-- name    : GlobalTheory.TruncCoord.truncCoord_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:22:34.228402+00:00
-- url     : https://prove2.me/theorems/cfae225e-eae7-46ae-a675-2afe8dcc6c28
-- title:
--   Trunc Coord: trunc Coord apply
-- statement:
--   The Trunc Coord construction uses the trunc Coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableSetInterPreimage.lean#L18-L21

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_1e.hex_55.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_NullZero
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.TruncCoord
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
noncomputable section

theorem GlobalTheory.TruncCoord.truncCoord_apply (n d : ℕ) (v : Fin d → ℂ) (k : Fin n) :
    truncCoord n d v k = if h : (k : ℕ) < d then v ⟨k, h⟩ else 0 := by sorry
