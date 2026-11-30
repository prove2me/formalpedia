-- Prove2me | Theorems.hex_7e.hex_d5.Thm_GlobalTheory_Count_Cartan_norm_pos_of_isUnit
-- name    : GlobalTheory.Count.Cartan.norm_pos_of_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:19.84995+00:00
-- url     : https://prove2.me/theorems/7ed58dc8-f03e-5612-bc22-1699bef3f29f
-- title:
--   Cartan: norm pos of is Unit
-- statement:
--   The Cartan construction uses the norm pos of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L325-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormPosOfIsUnit.lean#L325-L327

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}

theorem GlobalTheory.Count.Cartan.norm_pos_of_isUnit (hn : 1 ≤ n) {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) : 0 < ‖g‖ := by sorry
