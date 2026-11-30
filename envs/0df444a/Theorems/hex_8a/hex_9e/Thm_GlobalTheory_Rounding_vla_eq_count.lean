-- Prove2me | Theorems.hex_8a.hex_9e.Thm_GlobalTheory_Rounding_vla_eq_count
-- name    : GlobalTheory.Rounding.vla_eq_count
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:42:14.961874+00:00
-- url     : https://prove2.me/theorems/8a9e35be-9981-5c4a-8b5c-180caa21cf07
-- title:
--   Rounding: vla eq count
-- statement:
--   The Rounding construction uses the vla eq count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealRoundingRealExponentsBadPrimes.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealRoundingRealExponentsBadPrimes.lean#L70-L72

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

theorem GlobalTheory.Rounding.vla_eq_count (w : HeightOneSpectrum (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (Formalism.L2.Pj.QAt.vla w I : ℤ) = FractionalIdeal.count K w (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by sorry
