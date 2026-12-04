-- Prove2me | Theorems.hex_56.hex_87.Thm_GlobalTheory_JSW_MirCinf_val_toGLInf
-- name    : GlobalTheory.JSW.MirCinf.val_toGLInf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:45:32.33351+00:00
-- url     : https://prove2.me/theorems/568761c0-1496-5b6a-8f59-7c14c833905a
-- title:
--   Mir Cinf: val to GLInf
-- statement:
--   The Mir Cinf construction uses the val to GLInf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OnMatInfOfIsUnit.lean#L64-L66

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

theorem GlobalTheory.JSW.MirCinf.val_toGLInf {x : Matrix (Fin n) (Fin n) (Cinf E)} (h : IsUnit x) :
    (toGLInf x : Matrix (Fin n) (Fin n) (Cinf E)) = x := by sorry
