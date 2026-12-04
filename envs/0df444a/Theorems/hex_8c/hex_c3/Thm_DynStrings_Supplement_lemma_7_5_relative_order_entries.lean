-- Prove2me | Theorems.hex_8c.hex_c3.Thm_DynStrings_Supplement_lemma_7_5_relative_order_entries
-- name    : DynStrings.Supplement.lemma_7_5_relative_order_entries
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T20:39:34.832352+00:00
-- url     : https://prove2.me/theorems/8cc3a755-e147-509d-b51f-94c1d99b3236
-- title:
--   Lemma 7.5 — relative order entries
-- statement:
--   For any fixed valid family of orders, a nonempty string $X$, and a finite multiset $C$, the order entries newly needed after adding $X$ number at most $B\Lambda(X\mid C)$ for a universal constant $B$.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf#page=36

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.lemma_7_5_relative_order_entries :
    ∃ B : ℝ, 0 < B ∧ ∀ (α : Type) [DecidableEq α]
      (lt : ℕ → StrSym α → StrSym α → Prop), IsOrderFamily lt →
      ∀ (X : List α) (C : Multiset (List α)), X ≠ [] →
        let R := neededPairs lt (X ::ₘ C) \ neededPairs lt C
        R.Finite ∧ (R.ncard : ℝ) ≤ B * Lam X C := by sorry
