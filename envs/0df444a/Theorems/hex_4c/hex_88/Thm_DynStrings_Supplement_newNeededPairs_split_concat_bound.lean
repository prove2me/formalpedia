-- Prove2me | Theorems.hex_4c.hex_88.Thm_DynStrings_Supplement_newNeededPairs_split_concat_bound
-- name    : DynStrings.Supplement.newNeededPairs_split_concat_bound
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-09T19:21:53.625872+00:00
-- url     : https://prove2.me/theorems/4c88cc10-e179-5147-9c84-5c72a050fbd3
-- title:
--   Logarithmic bounds on new order entries after Split and Concat
-- statement:
--   Fix an admissible family of parse orders and two strings $X,Y$. Concatenation adds at most $5523\,\lg|XY|$ needed symbol-round pairs relative to the two source strings. Splitting $XY$ at their join adds at most $5502\,\lg|XY|$ needed pairs relative to the unsplit source. These bounds apply to every choice of the parse orders.
-- source:
--   Supporting bound for a Word-RAM refinement of Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 6, Theorem 6.1. Uses Fact 4.4 and Lemma 4.10 to count affected phrases and then needed order entries.

import Definitions.hex_d9.hex_68.Def_DynStrings_Supplement_NeededPairs
import Theorems.hex_ec.hex_5a.Thm_DynStrings_fact_4_4_local_sparsity
import Theorems.hex_2a.hex_88.Thm_DynStrings_lemma_4_10_locality_across_strings

open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.newNeededPairs_split_concat_bound {α : Type} [DecidableEq α]
    (lt : ℕ → StrSym α → StrSym α → Prop) (orders : IsOrderFamily lt) (left right : List α) :
    (((neededPairs lt {left ++ right} \ neededPairs lt (↑[left, right] : Multiset (List α))).ncard : ℝ) ≤
      5523 * lg ((left ++ right).length : ℝ)) ∧
    (((neededPairs lt (↑[left, right] : Multiset (List α)) \ neededPairs lt {left ++ right}).ncard : ℝ) ≤
      5502 * lg ((left ++ right).length : ℝ)) := by sorry
