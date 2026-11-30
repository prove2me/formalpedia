-- Prove2me | Theorems.hex_a4.hex_9e.Thm_GlobalTheory_BK_FrobDecay_bd_C
-- name    : GlobalTheory.BK.FrobDecay.bd_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:41.769464+00:00
-- url     : https://prove2.me/theorems/a49ecbe9-a6b8-5f35-ab53-bb2162ffb12c
-- title:
--   Frob Decay: bd C
-- statement:
--   The Frob Decay construction uses the bd C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L28-L32

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.FrobDecay.bd_C {ρ : ℝ} (x : K) : CoeffBd ρ ‖x‖ (C x) := by sorry
