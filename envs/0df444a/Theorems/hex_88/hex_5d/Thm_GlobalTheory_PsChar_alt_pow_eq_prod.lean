-- Prove2me | Theorems.hex_88.hex_5d.Thm_GlobalTheory_PsChar_alt_pow_eq_prod
-- name    : GlobalTheory.PsChar.alt_pow_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:06:35.363982+00:00
-- url     : https://prove2.me/theorems/885d483b-58b0-4f15-b8e0-2bff2cbdf065
-- title:
--   Ps Char: alt pow eq prod
-- statement:
--   The Ps Char construction uses the alt pow eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L7-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L7-L30

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_6b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.alt_pow_eq_prod {M A : Type*} [Monoid M] [CommRing A] (T : M → A) (y : M)
    (hy : ∀ m, 2 ≤ m → T (y ^ m) = 0) :
    ∀ (n : ℕ) (z : Fin n → M), (∀ i, ∃ a, 1 ≤ a ∧ z i = y ^ a) → alt T n z = ∏ i, T (z i)
  := by sorry
