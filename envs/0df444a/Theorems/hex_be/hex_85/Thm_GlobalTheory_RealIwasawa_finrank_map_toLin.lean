-- Prove2me | Theorems.hex_be.hex_85.Thm_GlobalTheory_RealIwasawa_finrank_map_toLin
-- name    : GlobalTheory.RealIwasawa.finrank_map_toLin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:41:17.00716+00:00
-- url     : https://prove2.me/theorems/be858cbe-0cdc-406e-be4a-77765cea1076
-- title:
--   Real Iwasawa: finrank map to Lin
-- statement:
--   The Real Iwasawa construction uses the finrank map to Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L319-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaDecompositionUnitaryIsotropicFlag.lean#L319-L323

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {n : ℕ}

theorem GlobalTheory.RealIwasawa.finrank_map_toLin (g h : Matrix (Fin n) (Fin n) ℂ) (hg : h * g = 1) (W : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ (W.map (Matrix.toLin' g)) = Module.finrank ℂ W := by sorry
