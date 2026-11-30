-- Prove2me | Theorems.hex_66.hex_cc.Thm_GlobalTheory_T_cpSeries_bounded_theta_level_value_one
-- name    : GlobalTheory.T.cpSeries_bounded_theta_level_value_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:11.380938+00:00
-- url     : https://prove2.me/theorems/66ccaa7d-edd4-4119-87cf-d663cd003be7
-- title:
--   T: cp Series bounded theta level value one
-- statement:
--   The T construction uses the cp Series bounded theta level value one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CpSeriesBoundedThetaLevelValueOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CpSeriesBoundedThetaLevelValueOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOne
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CpSeriesBoundedThetaLevelValueOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cpSeries_bounded_theta_level_value_one : ∀ (d q : ℕ) [Fact q.Prime] (M : Mdl q) (ω : ℂ_[q]) (θ G : ℂ → ℂ) (a : ℕ), d.Prime → d % 16 = 7 → Split d q → q ≠ 2 → IsOK d M.L → M.MChart ω → IsTh d θ → Differentiable ℂ G → G 0 = 1 → (∀ x, InOK d x → ∀ z, G (z + x) * (Complex.exp ((Real.pi : ℂ) * Complex.I * ((Complex.normSq x : ℝ) : ℂ)) * Complex.exp (-(Real.pi : ℂ) * h1 d z x - (Real.pi : ℂ) / 2 * h1 d x x)) ^ a = G z) → (∀ z, G z = 0 → PrimeTo d q z) → Bd 1 (hat M.ι (C ω * logS) G) := by sorry
