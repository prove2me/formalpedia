-- Prove2me | Theorems.hex_7f.hex_69.Thm_GlobalTheory_LatDom_detNorm_scl_pos
-- name    : GlobalTheory.LatDom.detNorm_scl_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:20.161855+00:00
-- url     : https://prove2.me/theorems/7f69f169-d1a2-5a81-92e0-d102491c575c
-- title:
--   Lat Dom: det Norm scl pos
-- statement:
--   The Lat Dom construction uses the det Norm scl pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L291-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L291-L297

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.LatDom.detNorm_scl_pos {t : ℝ} (ht : 0 < t) {x : MatInf E j} (hx : 0 < detNorm E j x) :
    0 < detNorm E j (scl t x) := by sorry
