-- Prove2me | Theorems.hex_5d.hex_30.Thm_GlobalTheory_HalfGeo_linSt_norm_sub_le_max
-- name    : GlobalTheory.HalfGeo.linSt_norm_sub_le_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:08:19.55928+00:00
-- url     : https://prove2.me/theorems/5d301539-f1ff-5bf6-b389-9485515effa9
-- title:
--   Half Geo: lin St norm sub le max
-- statement:
--   The Half Geo construction uses the lin St norm sub le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L22-L24

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_8d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HalfGeo

theorem GlobalTheory.HalfGeo.linSt_norm_sub_le_max {K : Type} [NormedField K] [IsUltrametricDist K] (x y : K) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by sorry
