-- Prove2me | Theorems.hex_4a.hex_3c.Thm_GlobalTheory_invDifferent_exists_max_valuation
-- name    : GlobalTheory.invDifferent_exists_max_valuation
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:37.207561+00:00
-- url     : https://prove2.me/theorems/4a3c1d55-d269-576e-9f44-b0a0657fc70d
-- title:
--   Global Theory: inv Different exists max valuation
-- statement:
--   The Global Theory construction uses the inv Different exists max valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentMaxValuation.lean#L8-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInverseDifferentMaxValuation.lean#L8-L65

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInverseDifferentMaxValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.invDifferent_exists_max_valuation :
    ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)), ∃ e : E, e ≠ 0 ∧
      (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e))) ∧
      ∀ f : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * f))) →
        w.valuation E f ≤ w.valuation E e := by sorry
