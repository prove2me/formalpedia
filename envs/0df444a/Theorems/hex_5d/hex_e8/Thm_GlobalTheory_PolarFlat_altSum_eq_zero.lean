-- Prove2me | Theorems.hex_5d.hex_e8.Thm_GlobalTheory_PolarFlat_altSum_eq_zero
-- name    : GlobalTheory.PolarFlat.altSum_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:14:45.371639+00:00
-- url     : https://prove2.me/theorems/5de83521-ad22-5e01-ba6e-e30eb69c08d1
-- title:
--   Polar Flat: alt Sum eq zero
-- statement:
--   The Polar Flat construction uses the alt Sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationFunctionalVanishesOnMonomial.lean#L7-L15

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

theorem GlobalTheory.PolarFlat.altSum_eq_zero {M : Type} [AddCommGroup M] (D : ℕ) (j : Fin D) (g : Finset (Fin D) → M)
    (hg : ∀ S, j ∉ S → g (insert j S) = g S) :
    ∑ S : Finset (Fin D), ((-1 : ℤ) ^ S.card) • g S = 0 := by sorry
