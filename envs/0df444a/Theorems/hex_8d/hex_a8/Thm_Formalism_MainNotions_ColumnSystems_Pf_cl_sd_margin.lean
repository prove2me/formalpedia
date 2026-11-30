-- Prove2me | Theorems.hex_8d.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_cl_sd_margin
-- name    : Formalism.MainNotions.ColumnSystems.Pf.cl_sd_margin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:14:00.516252+00:00
-- url     : https://prove2.me/theorems/8da8a63c-2558-5852-9ed8-1ec3c93636b3
-- title:
--   Pf: cl sd margin
-- statement:
--   The Pf construction uses the cl sd margin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L224-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L224-L240

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.cl_sd_margin (m A0 M : ℕ) (hA : 0 < A0) (hM : M ≤ A0) :
    (1 - (m : ℝ) * (M : ℝ) / (A0 : ℝ)) * (sd m A0 : ℝ) ≤ (sd m (A0 - M) : ℝ) := by sorry
