-- Prove2me | Theorems.hex_d7.hex_91.Thm_GlobalTheory_FullRankCoinv_UnitMinor_det_one_updateCol_eq
-- name    : GlobalTheory.FullRankCoinv.UnitMinor.det_one_updateCol_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:15:14.255622+00:00
-- url     : https://prove2.me/theorems/d791d6cd-6b98-5aa9-8b4c-ca4ccb61b1b0
-- title:
--   Unit Minor: det one update Col eq
-- statement:
--   The Unit Minor construction uses the det one update Col eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorTranslate.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitMinorTranslate.lean#L13-L15

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
import Definitions.hex_64.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitMinorTranslate
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.UnitMinor

theorem GlobalTheory.FullRankCoinv.UnitMinor.det_one_updateCol_eq {K : Type} [Field K] {n : ℕ} (i : Fin n) (c : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol i c).det = c i := by sorry
