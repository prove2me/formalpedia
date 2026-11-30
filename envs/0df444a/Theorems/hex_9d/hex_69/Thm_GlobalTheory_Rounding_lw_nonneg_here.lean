-- Prove2me | Theorems.hex_9d.hex_69.Thm_GlobalTheory_Rounding_lw_nonneg_here
-- name    : GlobalTheory.Rounding.lw_nonneg_here
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:42:22.779133+00:00
-- url     : https://prove2.me/theorems/9d690f8d-cc63-58af-99c7-2d8f8dedac02
-- title:
--   Rounding: lw nonneg here
-- statement:
--   The Rounding construction uses the lw nonneg here property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealRoundingRealExponentsBadPrimes.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealRoundingRealExponentsBadPrimes.lean#L13-L17

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_42.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealRoundingRealExponentsBadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory GlobalTheory.Rounding
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.Rounding.lw_nonneg_here (w : HeightOneSpectrum (𝓞 K)) : 0 ≤ lw K w := by sorry
