-- Prove2me | Theorems.hex_b4.hex_40.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_comp
-- name    : GlobalTheory.CxCoh.QAtFormal.qAt_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:40:27.603376+00:00
-- url     : https://prove2.me/theorems/b440fffe-4298-5f35-bfc3-3803e55ffaca
-- title:
--   QAt Formal: q At comp
-- statement:
--   The QAt Formal construction uses the q At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L24-L48

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.QAtFormal
universe u
variable {C : Type u} [Category.{0} C] (K : Cx C)

theorem GlobalTheory.CxCoh.QAtFormal.qAt_comp {T T' T'' : C} (a : T ⟶ T') (b : T' ⟶ T'') (ha : K.QAt a) (hb : K.QAt b) :
    K.QAt (a ≫ b) := by sorry
