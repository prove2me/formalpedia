-- Prove2me | Theorems.hex_c3.hex_87.Thm_GlobalTheory_EX_Scales_scale_mem
-- name    : GlobalTheory.EX.Scales.scale_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:33:47.907101+00:00
-- url     : https://prove2.me/theorems/c387b262-ff4a-5237-8be3-12f885bf68c7
-- title:
--   Scales: scale mem
-- statement:
--   The Scales construction uses the scale mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean#L31-L32

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions
open GlobalTheory.EX.Scales
variable {la : ℝ}

theorem GlobalTheory.EX.Scales.scale_mem (S : Scales la) {x eps : ℝ} (hx : 1 < x) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hw : x ∈ S.Win) :
    S.Mem (S.scale x eps hx h0 h1) := by sorry
