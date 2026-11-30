-- Prove2me | Theorems.hex_6e.hex_bc.Thm_GlobalTheory_setLIntegral_ball_pi_prod_lt_top
-- name    : GlobalTheory.setLIntegral_ball_pi_prod_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:44.993142+00:00
-- url     : https://prove2.me/theorems/6ebc4393-d455-5651-a0b6-c71bb9819627
-- title:
--   Global Theory: set LIntegral ball pi prod lt top
-- statement:
--   The Global Theory construction uses the set LIntegral ball pi prod lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFinite.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductIntegralFinite.lean#L8-L29

import Mathlib
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.setLIntegral_ball_pi_prod_lt_top {e : ℕ} (r : ℝ) (f : Fin e → ℂ → ENNReal)
    (hf : ∀ k, Measurable (f k)) (hfin : ∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, f k u < ⊤) :
    ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) < ⊤ := by sorry
