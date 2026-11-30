-- Prove2me | Theorems.hex_b0.hex_8f.Thm_GlobalTheory_CxCoh_VertQ_vertical_h0_injective
-- name    : GlobalTheory.CxCoh.VertQ.vertical_h0_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:17.217125+00:00
-- url     : https://prove2.me/theorems/b08fb86e-8ae9-5d0d-b90e-3c0f4a83224d
-- title:
--   Vert Q: vertical h0 injective
-- statement:
--   The Vert Q construction uses the vertical h0 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L40-L48

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertQ
universe a b
variable {C : Type a} [Category.{0} C] {C' : Type b} [Category.{0} C']

theorem GlobalTheory.CxCoh.VertQ.vertical_h0_injective {K : Cx C} {K' : Cx C'} (m : CxMap K K') (hq : m.QAll) :
    Function.Injective m.vert.h0 := by sorry
