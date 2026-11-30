-- Prove2me | Theorems.hex_82.hex_10.Thm_GlobalTheory_FlagHookShift_telescope
-- name    : GlobalTheory.FlagHookShift.telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:34:35.6175+00:00
-- url     : https://prove2.me/theorems/8210ac66-4323-4fea-82a1-ee178a2e6d58
-- title:
--   Flag Hook Shift: telescope
-- statement:
--   The Flag Hook Shift construction uses the telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L157-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L157-L162

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift

theorem GlobalTheory.FlagHookShift.telescope {R : Type} [CommRing R] (T : ℕ → R) (m : ℕ) :
    ∑ r ∈ range (m + 1), (-1 : R) ^ r * (T r + if r = 0 then 0 else T (r - 1)) =
      (-1) ^ m * T m := by sorry
