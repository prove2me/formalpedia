-- Prove2me | Theorems.hex_70.hex_2d.Thm_GlobalTheory_IwConst_tendsto_ofReal_mul_of_one
-- name    : GlobalTheory.IwConst.tendsto_ofReal_mul_of_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:09.078319+00:00
-- url     : https://prove2.me/theorems/702dc464-25d4-586b-af7d-9bd7c0c6af72
-- title:
--   Iw Const: tendsto of Real mul of one
-- statement:
--   The Iw Const construction uses the tendsto of Real mul of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoSmallBallDensityOfSqueeze.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoSmallBallDensityOfSqueeze.lean#L35-L44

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

theorem GlobalTheory.IwConst.tendsto_ofReal_mul_of_one (g : ℝ → ℝ) (v : ENNReal) (hv : v ≠ ⊤)
    (hg : ContinuousAt g 0) (h0 : g 0 = 1) :
    Tendsto (fun η : ℝ => ENNReal.ofReal (g η) * v) (𝓝[>] (0 : ℝ)) (𝓝 v) := by sorry
