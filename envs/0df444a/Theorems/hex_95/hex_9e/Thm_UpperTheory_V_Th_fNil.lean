-- Prove2me | Theorems.hex_95.hex_9e.Thm_UpperTheory_V_Th_fNil
-- name    : UpperTheory.V.Th.fNil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:27.613506+00:00
-- url     : https://prove2.me/theorems/959e83c2-daef-45ad-b9b4-2042b29740eb
-- title:
--   Th: f Nil
-- statement:
--   The Th construction uses the f Nil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/FNil.lean#L3-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/FNil.lean#L3-L43

import Mathlib
import Definitions.hex_d2.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_FNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.V.Th.fNil :
    ∀ (K S : Type) [CommRing K] [IsDomain K] [CommRing S] (f : K →+* S) (n N q : ℕ) (α : Fin n → K) (U : Fin n → S), (∀ k, (U k - f (α k)) ^ N = 0) → ¬ (∀ i i', i ≠ i' → α i ≠ α i' ∧ α i ≠ (q : K) * α i') → (∏ i : Fin n, ∏ i' ∈ Finset.univ.erase i, (U i - U i') * (U i - (q : S) * U i')) ^ (2 * N) = 0 := by sorry
