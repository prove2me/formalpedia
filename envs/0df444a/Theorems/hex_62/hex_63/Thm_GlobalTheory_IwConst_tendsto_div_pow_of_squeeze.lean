-- Prove2me | Theorems.hex_62.hex_63.Thm_GlobalTheory_IwConst_tendsto_div_pow_of_squeeze
-- name    : GlobalTheory.IwConst.tendsto_div_pow_of_squeeze
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:13.602152+00:00
-- url     : https://prove2.me/theorems/62638f1c-f6d7-5666-8129-d942535b9787
-- title:
--   Iw Const: tendsto div pow of squeeze
-- statement:
--   The Iw Const construction uses the tendsto div pow of squeeze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoSmallBallDensityOfSqueeze.lean#L46-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoSmallBallDensityOfSqueeze.lean#L46-L81

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoSmallBallDensityOfSqueeze
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.tendsto_div_pow_of_squeeze (f : ℝ → ENNReal) (d : ℕ) (v : ENNReal) (hv : v ≠ ⊤)
    (h : ∀ η : ℝ, 0 < η → ∃ b : ℝ → ENNReal,
      Tendsto (fun r : ℝ => b r / ENNReal.ofReal (r ^ d)) (𝓝[>] (0 : ℝ)) (𝓝 v) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), b (r / (1 + η)) ≤ ENNReal.ofReal (1 + η) * f r ∧
        f r ≤ ENNReal.ofReal (1 + η) * b ((1 + η) * r)) :
    Tendsto (fun r : ℝ => f r / ENNReal.ofReal (r ^ d)) (𝓝[>] (0 : ℝ)) (𝓝 v) := by sorry
