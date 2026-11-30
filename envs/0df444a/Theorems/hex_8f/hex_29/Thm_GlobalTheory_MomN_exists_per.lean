-- Prove2me | Theorems.hex_8f.hex_29.Thm_GlobalTheory_MomN_exists_per
-- name    : GlobalTheory.MomN.exists_per
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:45.744136+00:00
-- url     : https://prove2.me/theorems/8f29dc7b-8df4-583f-88c3-feec98cff618
-- title:
--   Mom N: exists per
-- statement:
--   The Mom N construction uses the exists per property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LawsAndChart.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LawsAndChart.lean#L38-L47

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_e9.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLawsUnitPeriod
import Definitions.hex_26.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LawsAndChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne GlobalTheory.MomN
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.exists_per : ∀ (d q : ℕ) [Fact q.Prime] (ι : ℂ ≃+* ℂ_[q]), d.Prime → d % 16 = 7 → Split d q →
    ∃ (δ₀ : ℂ) (θ : ℂ → ℂ) (Ω : ℂ_[q]), Per d ι δ₀ θ Ω := by sorry
