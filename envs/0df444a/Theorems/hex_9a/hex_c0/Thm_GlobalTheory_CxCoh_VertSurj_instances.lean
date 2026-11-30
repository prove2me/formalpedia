-- Prove2me | Theorems.hex_9a.hex_c0.Thm_GlobalTheory_CxCoh_VertSurj_instances
-- name    : GlobalTheory.CxCoh.VertSurj.instances
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:19.44989+00:00
-- url     : https://prove2.me/theorems/9ac094ee-7afb-5e5c-ba45-3a17382e7085
-- title:
--   Vert Surj: instances
-- statement:
--   The Vert Surj construction uses the instances property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniverses.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniverses.lean#L84-L86

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH1SurjectiveUniverses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertSurj
universe a b

theorem GlobalTheory.CxCoh.VertSurj.instances : VertHas.{1,1} (fun m ↦ Function.Surjective m.h1) ∧
    VertHas.{1,0} (fun m ↦ Function.Surjective m.h1) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h1) := by sorry
