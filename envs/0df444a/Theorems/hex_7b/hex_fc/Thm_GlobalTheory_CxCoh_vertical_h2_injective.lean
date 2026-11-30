-- Prove2me | Theorems.hex_7b.hex_fc.Thm_GlobalTheory_CxCoh_vertical_h2_injective
-- name    : GlobalTheory.CxCoh.vertical_h2_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:58.295776+00:00
-- url     : https://prove2.me/theorems/7bfc66bf-777c-5949-8425-9010faed5dc9
-- title:
--   Cx Coh: vertical h2 injective
-- statement:
--   The Cx Coh construction uses the vertical h2 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniverses.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2InjectiveAllUniverses.lean#L75-L86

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

theorem GlobalTheory.CxCoh.vertical_h2_injective : VertHas.{a, b} (fun m ↦ Function.Injective m.h2) := by sorry
