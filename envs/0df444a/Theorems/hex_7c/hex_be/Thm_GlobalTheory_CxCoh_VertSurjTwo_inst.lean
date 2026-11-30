-- Prove2me | Theorems.hex_7c.hex_be.Thm_GlobalTheory_CxCoh_VertSurjTwo_inst
-- name    : GlobalTheory.CxCoh.VertSurjTwo.inst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:11.210174+00:00
-- url     : https://prove2.me/theorems/7cbebca1-6031-5183-a57c-b07e77080809
-- title:
--   Vert Surj Two: inst
-- statement:
--   The Vert Surj Two construction uses the inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2SurjectiveUniverses.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH2SurjectiveUniverses.lean#L120-L122

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniverses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertSurjTwo
universe a b
variable {C' : Type b} [Category.{0} C']

theorem GlobalTheory.CxCoh.VertSurjTwo.inst : VertHas.{1,1} (fun m ↦ Function.Surjective m.h2) ∧
    VertHas.{1,0} (fun m ↦ Function.Surjective m.h2) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h2) := by sorry
