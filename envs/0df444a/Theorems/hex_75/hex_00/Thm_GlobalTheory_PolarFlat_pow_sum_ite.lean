-- Prove2me | Theorems.hex_75.hex_00.Thm_GlobalTheory_PolarFlat_pow_sum_ite
-- name    : GlobalTheory.PolarFlat.pow_sum_ite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:24:20.235325+00:00
-- url     : https://prove2.me/theorems/750000f1-3bd0-531d-969b-08eae1d873e7
-- title:
--   Polar Flat: pow sum ite
-- statement:
--   The Polar Flat construction uses the pow sum ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L41-L47

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_30.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt
open GlobalTheory GlobalTheory.PolarFlat

theorem GlobalTheory.PolarFlat.pow_sum_ite (D : ℕ) (S : Finset (Fin D)) :
    (∑ i, if i ∈ S then (X i : MvPolynomial (Fin D) ℝ) else 0) ^ D =
      ∑ f : Fin D → Fin D, if ∀ t, f t ∈ S then ∏ t, (X (f t) : MvPolynomial (Fin D) ℝ) else 0 := by sorry
