-- Prove2me | Theorems.hex_b4.hex_7d.Thm_GlobalTheory_CxCoh_VertSurj_surj_of_id
-- name    : GlobalTheory.CxCoh.VertSurj.surj_of_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:41:57.325128+00:00
-- url     : https://prove2.me/theorems/b47d3b95-d83c-4099-8c18-d7e060b09d94
-- title:
--   Vert Surj: surj of id
-- statement:
--   The Vert Surj construction uses the surj of id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniverses.lean#L9-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH1SurjectiveUniverses.lean#L9-L78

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

theorem GlobalTheory.CxCoh.VertSurj.surj_of_id {C' : Type b} [Category.{0} C'] {K K' : Cx C'} (m : CxMap K K')
    (hG : m.G = 𝟭 C') (hQ : m.QAll) : Function.Surjective m.h1 := by sorry
