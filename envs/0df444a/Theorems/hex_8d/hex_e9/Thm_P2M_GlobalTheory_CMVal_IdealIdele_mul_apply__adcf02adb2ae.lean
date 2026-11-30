-- Prove2me | Theorems.hex_8d.hex_e9.Thm_P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae
-- name    : P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:37:30.569049+00:00
-- url     : https://prove2.me/theorems/8de9044a-f4eb-58e1-83db-6cb27d1678d4
-- title:
--   P2 M Global Theory CMVal Ideal Idele mul apply  adcf02adb2ae: P2 M Global Theory CMVal Ideal Idele mul apply  adcf02adb2ae
-- statement:
--   The P2 M Global Theory CMVal Ideal Idele mul apply  adcf02adb2ae construction uses the P2 M Global Theory CMVal Ideal Idele mul apply  adcf02adb2ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformiserIdeleMultiplicativeOnIdeals.lean#L41-L42

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]

theorem P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae (a b : (Af E)ˣ) (w : HeightOneSpectrum (𝓞 E)) :
    ((a * b : (Af E)ˣ) : Af E) w = (a : Af E) w * (b : Af E) w := by sorry

alias «GlobalTheory».«CMVal».«IdealIdele».«mul_apply'» := P2M_GlobalTheory_CMVal_IdealIdele_mul_apply__adcf02adb2ae
