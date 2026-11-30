-- Prove2me | Theorems.hex_4e.hex_4a.Thm_GlobalTheory_DivCls_classes_finite
-- name    : GlobalTheory.DivCls.classes_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:54:51.196654+00:00
-- url     : https://prove2.me/theorems/4e4afab4-8169-4a0d-b4cd-2bd0cd8b0d44
-- title:
--   Div Cls: classes finite
-- statement:
--   The Div Cls construction uses the classes finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedEqRepMulNormMulFixedUnit.lean#L8-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FixedEqRepMulNormMulFixedUnit.lean#L8-L39

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_d2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedEqRepMulNormMulFixedUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
open GlobalTheory GlobalTheory.DivCls

theorem GlobalTheory.DivCls.classes_finite (E : Type) [Field E] [NumberField E] : ∃ T : Finset (HeightOneSpectrum (𝓞 E) → ℤ),
      ∀ g : HeightOneSpectrum (𝓞 E) → ℤ, (Function.support g).Finite →
        ∃ r ∈ T, ∃ a : E, a ≠ 0 ∧ ∀ P, g P = r P + ord P a := by sorry
