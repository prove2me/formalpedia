-- Prove2me | Theorems.hex_b8.hex_1d.Thm_GlobalTheory_ExpStrictUpper_tendsto_scale
-- name    : GlobalTheory.ExpStrictUpper.tendsto_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:07:26.9429+00:00
-- url     : https://prove2.me/theorems/b81d744f-22f6-5044-99f7-b9c784c08c5b
-- title:
--   Exp Strict Upper: tendsto scale
-- statement:
--   The Exp Strict Upper construction uses the tendsto scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExpInjectiveStrictUpperTriangular.lean#L29-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExpInjectiveStrictUpperTriangular.lean#L29-L45

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_7e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpBallUMemNhds
import Definitions.hex_85.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExpInjectiveStrictUpperTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open GlobalTheory GlobalTheory.ExpStrictUpper

theorem GlobalTheory.ExpStrictUpper.tendsto_scale {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) (hX : ∀ i j, j ≤ i → X i j = 0) :
    Tendsto (fun τ : ℂ => (Matrix.of fun i j : Fin m => τ ^ ((j : ℕ) - (i : ℕ)) * X i j))
      (𝓝 0) (𝓝 0) := by sorry
