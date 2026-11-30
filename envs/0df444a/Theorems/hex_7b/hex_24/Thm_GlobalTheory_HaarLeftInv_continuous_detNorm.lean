-- Prove2me | Theorems.hex_7b.hex_24.Thm_GlobalTheory_HaarLeftInv_continuous_detNorm
-- name    : GlobalTheory.HaarLeftInv.continuous_detNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:06.816066+00:00
-- url     : https://prove2.me/theorems/7b249d37-e37e-49e7-9260-d25e477fcebd
-- title:
--   Haar Left Inv: continuous det Norm
-- statement:
--   The Haar Left Inv construction uses the continuous det Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingMulLeft.lean#L45-L49

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_c9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearIndependentSkew
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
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
open GlobalTheory GlobalTheory.HaarLeftInv
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.HaarLeftInv.continuous_detNorm :
    Continuous (fun x : InfinitePlace E → Fin j → Fin j → ℂ => detNorm E j x) := by sorry
