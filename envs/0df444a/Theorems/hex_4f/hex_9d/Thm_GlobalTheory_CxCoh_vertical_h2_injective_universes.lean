-- Prove2me | Theorems.hex_4f.hex_9d.Thm_GlobalTheory_CxCoh_vertical_h2_injective_universes
-- name    : GlobalTheory.CxCoh.vertical_h2_injective_universes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:01.354327+00:00
-- url     : https://prove2.me/theorems/4f9da4d7-6532-588d-bd1a-8cec4afdbd3c
-- title:
--   Cx Coh: vertical h2 injective universes
-- statement:
--   The Cx Coh construction uses the vertical h2 injective universes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniverses.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniverses.lean#L88-L91

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniverses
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
open CategoryTheory
open GlobalTheory GlobalTheory.CxCoh
universe a b

theorem GlobalTheory.CxCoh.vertical_h2_injective_universes :
    VertHas.{1,1} (fun m ↦ Function.Injective m.h2) ∧ VertHas.{1,0} (fun m ↦ Function.Injective m.h2) ∧
      VertHas.{0,0} (fun m ↦ Function.Injective m.h2) := by sorry
