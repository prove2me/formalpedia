-- Prove2me | Theorems.hex_ca.hex_26.Thm_GlobalTheory_LeviIso_measurableEmbedding_uMat
-- name    : GlobalTheory.LeviIso.measurableEmbedding_uMat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:51:01.623837+00:00
-- url     : https://prove2.me/theorems/ca2612ac-0c4a-5a8e-911f-6e13b9119fcb
-- title:
--   Levi Iso: measurable Embedding u Mat
-- statement:
--   The Levi Iso construction uses the measurable Embedding u Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableUnitaryLeviBlockMap.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsMeasurableUnitaryLeviBlockMap.lean#L27-L32

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_49.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMap
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ isClosedEmbeddingMatrix)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso

theorem GlobalTheory.LeviIso.measurableEmbedding_uMat {n : ℕ} (ε : Fin n → Bool) :
    MeasurableEmbedding fun g : UJ ε => (fun r s => uMat g r s : Fin n → Fin n → ℂ) := by sorry
