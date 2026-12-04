-- Prove2me | Theorems.hex_a5.hex_dd.Thm_GlobalTheory_JSW_MirCinf_onMatInf_of_isUnit
-- name    : GlobalTheory.JSW.MirCinf.onMatInf_of_isUnit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:43:13.752329+00:00
-- url     : https://prove2.me/theorems/a5dd84eb-1ab6-5261-b61d-27d5fb494c93
-- title:
--   Mir Cinf: on Mat Inf of is Unit
-- statement:
--   The Mir Cinf construction uses the on Mat Inf of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L72-L74

import Mathlib
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep
open scoped FourierTransform ContDiff
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.onMatInf_of_isUnit (W : GL (Fin n) (Cinf E) → ℂ) {x : Matrix (Fin n) (Fin n) (Cinf E)} (h : IsUnit x) :
    onMatInf W x = W (toGLInf x) := by sorry
