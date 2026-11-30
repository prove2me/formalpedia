-- Prove2me | Theorems.hex_72.hex_62.Thm_P2M_GlobalTheory_T_measure_eq_of_lintegral_smooth_eq__db94197fd0fc
-- name    : P2M_GlobalTheory_T_measure_eq_of_lintegral_smooth_eq__db94197fd0fc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:20:50.440165+00:00
-- url     : https://prove2.me/theorems/7262ac85-19ec-5284-a73f-677aa1a50d2f
-- title:
--   P2 M Global Theory T measure eq of lintegral smooth eq  db94197fd0fc: P2 M Global Theory T measure eq of lintegral smooth eq  db94197fd0fc
-- statement:
--   The P2 M Global Theory T measure eq of lintegral smooth eq  db94197fd0fc construction uses the P2 M Global Theory T measure eq of lintegral smooth eq  db94197fd0fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEqStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasureEqOfLintegralSmoothEqStatement.lean#L5-L6

import Mathlib
import Definitions.hex_34.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEq
import Definitions.hex_26.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureEqOfLintegralSmoothEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_measure_eq_of_lintegral_smooth_eq__db94197fd0fc : ∀ (N : ℕ) (m₁ m₂ : Measure (Fin N → ℝ)) [IsFiniteMeasureOnCompacts m₂], (∀ φ : (Fin N → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) → ∫⁻ x, ENNReal.ofReal (φ x) ∂m₁ = ∫⁻ x, ENNReal.ofReal (φ x) ∂m₂) → m₁ = m₂ := by sorry

alias «GlobalTheory».«T».«measure_eq_of_lintegral_smooth_eq'» := P2M_GlobalTheory_T_measure_eq_of_lintegral_smooth_eq__db94197fd0fc
