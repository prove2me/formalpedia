-- Prove2me | Theorems.hex_74.hex_c2.Thm_GlobalTheory_IwConst_VagBody_exists_cutoff
-- name    : GlobalTheory.IwConst.VagBody.exists_cutoff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:04:02.194288+00:00
-- url     : https://prove2.me/theorems/74c2248f-cec8-5699-a2fe-a1b1719ba8de
-- title:
--   Vag Body: exists cutoff
-- statement:
--   The Vag Body construction uses the exists cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledMeasureGaugeUnitBody.lean#L100-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoRescaledMeasureGaugeUnitBody.lean#L100-L122

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledMeasureGaugeUnitBody
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.VagBody
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.IwConst.VagBody.exists_cutoff (ρ : V → ℝ) (hc : Continuous ρ) {s t : ℝ} (hst : s < t) :
    ∃ φ : V → ℝ, Continuous φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧ (∀ x, ρ x ≤ s → φ x = 1) ∧
      ∀ x, ¬ ρ x ≤ t → φ x = 0 := by sorry
