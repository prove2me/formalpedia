-- Prove2me | Theorems.hex_94.hex_36.Thm_GlobalTheory_PolarFlat_polar
-- name    : GlobalTheory.PolarFlat.polar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:23:55.222481+00:00
-- url     : https://prove2.me/theorems/94368724-cba1-5136-a6b1-4a57c411989e
-- title:
--   Polar Flat: polar
-- statement:
--   The Polar Flat construction uses the polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L49-L71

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

theorem GlobalTheory.PolarFlat.polar (D : ℕ) :
    ∑ S : Finset (Fin D), ((-1 : ℤ) ^ S.card) • (∑ i, if i ∈ S then (X i : MvPolynomial (Fin D) ℝ) else 0) ^ D =
      (Finset.univ.filter fun f : Fin D → Fin D => Function.Surjective f).card •
        (((-1 : ℤ) ^ D) • ∏ k, (X k : MvPolynomial (Fin D) ℝ)) := by sorry
