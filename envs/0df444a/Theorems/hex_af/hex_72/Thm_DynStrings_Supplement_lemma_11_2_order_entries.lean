-- Prove2me | Theorems.hex_af.hex_72.Thm_DynStrings_Supplement_lemma_11_2_order_entries
-- name    : DynStrings.Supplement.lemma_11_2_order_entries
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:39:32.36915+00:00
-- url     : https://prove2.me/theorems/af725159-fe2a-5e5f-8a5d-fbee693c0833
-- title:
--   Lemma 11.2(a) — deterministic collection bounds
-- statement:
--   For every choice of the orders and every finite collection $W$ of nonempty strings, the union grammar has at most $B D_W$ distinct symbols, and $R(W)$ consists of at most $B D_W$ needed order entries. The constant $B$ is universal.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=55

import Definitions.hex_ac.hex_40.Def_DynStrings_Supplement_CollParams
import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.lemma_11_2_order_entries :
    ∃ B : ℝ, 0 < B ∧
      ∀ (lt : ℕ → StrSym ℕ → StrSym ℕ → Prop), IsOrderFamily lt →
        ∀ (W : Multiset (List ℕ)), (∀ Z ∈ W, Z ≠ []) →
          ((W.toFinset.biUnion (fun Z => grammar lt Z)).card : ℝ) ≤ B * DColl W ∧
          (neededPairs lt W).Finite ∧ ((neededPairs lt W).ncard : ℝ) ≤ B * DColl W := by sorry
