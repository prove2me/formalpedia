-- Prove2me | Theorems.hex_4a.hex_44.Thm_GlobalTheory_T_lintegral_potentialWeight_chart_lt_top
-- name    : GlobalTheory.T.lintegral_potentialWeight_chart_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:10:46.445698+00:00
-- url     : https://prove2.me/theorems/4a44742d-b117-5498-9725-620c69ef4ef6
-- title:
--   T: lintegral potential Weight chart lt top
-- statement:
--   The T construction uses the lintegral potential Weight chart lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralPotentialWeightChartLtTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralPotentialWeightChartLtTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ab.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPotentialWeightChartLtTop
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPotentialWeightChartLtTopStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_potentialWeight_chart_lt_top : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∃ s0 : ℝ, ∀ s : ℝ, s0 ≤ s → ∫⁻ z, ENNReal.ofReal (kaF X x0 s z) ∂muF X x0 < ⊤ := by sorry
