-- Prove2me | Theorems.hex_85.hex_91.Thm_GlobalTheory_CxCoh_Cx_fnMap_h1_bijective
-- name    : GlobalTheory.CxCoh.Cx.fnMap_h1_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:43:35.735692+00:00
-- url     : https://prove2.me/theorems/8591f33c-803d-454b-b36c-8c6253b099c2
-- title:
--   Cx: fn Map h1 bijective
-- statement:
--   The Cx construction uses the fn Map h1 bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH1Bijective.lean#L7-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ForgetPositiveH1Bijective.lean#L7-L67

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_b8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH1Bijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.Cx

theorem GlobalTheory.CxCoh.Cx.fnMap_h1_bijective (C : Type 1) [Category.{0} C] (K : Cx C) (hA0 : K.M1.Ac0)
    (hA1 : K.M1.Ac1) (hB0 : K.M2.Ac0) : Function.Bijective K.fnMap.h1 := by sorry
