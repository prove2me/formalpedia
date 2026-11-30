-- Prove2me | Theorems.hex_aa.hex_a7.Thm_UpperTheory_V_Th_powRel
-- name    : UpperTheory.V.Th.powRel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:19.490309+00:00
-- url     : https://prove2.me/theorems/aaa74464-8f3f-558b-a44e-7b988d9be3f5
-- title:
--   Th: pow Rel
-- statement:
--   The Th construction uses the pow Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/PowRel.lean#L14-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/NilpotentHeckeOperators/PowRel.lean#L14-L50

import Mathlib
import Definitions.hex_b8.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_NilpotentHeckeOperators_PowRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open Polynomial

theorem UpperTheory.V.Th.powRel :
    ∀ (K S : Type) [CommRing K] [CommRing S] (f : K →+* S) (n N E : ℕ) (P T : Matrix (Fin n) (Fin n) K) (α : Fin n → K) (β : K) (U : Fin n → S) (i : Fin n), N ≤ E + 1 → (∀ k, (U k - f (α k)) ^ N = 0) → (List.ofFn fun k => if k = i then 1 else P - α k • (1 : Matrix (Fin n) (Fin n) K)).prod * (T - β • (1 : Matrix (Fin n) (Fin n) K)) = 0 → (List.ofFn fun k => if k = i then 1 else P.map f - U k • (1 : Matrix (Fin n) (Fin n) S)).prod ^ (E + 1) * (T.map f - f β • (1 : Matrix (Fin n) (Fin n) S)) = 0 := by sorry
