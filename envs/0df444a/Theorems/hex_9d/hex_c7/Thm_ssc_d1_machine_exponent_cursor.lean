-- Prove2me | Theorems.hex_9d.hex_c7.Thm_ssc_d1_machine_exponent_cursor
-- name    : ssc_d1_machine_exponent_cursor
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:51.234863+00:00
-- url     : https://prove2.me/theorems/9dc713ee-23fb-5b40-8822-647fee545973
-- title:
--   Time and space of the exponent cursor
-- statement:
--   A fixed one-tape machine realizes every transition of the ordered affordable-exponent iterator. There are at most one plus the number of tiers times the number of outputs in prefix visits, and the frontier on tape has a separate polynomial bound.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_17.hex_70.Def_SscModeCursorBudget

open Ssc Ssc.D1 Ssc.D1.ModeCursor Ssc.D1.ModeCursorTape

theorem ssc_d1_machine_exponent_cursor :
    ∃ (q : ℕ) (M : Machine q) (D : ℕ),0<D ∧
      (∀ stack : List ModeCursor.Task,let word := (frontier stack).map Ssc.bit
        ∃t≤(word.length+2)^D,HaltsUsing M word (fun out=>out=result (step stack).1 (step stack).2) t ((word.length+2)^D)) ∧
      ∀ (tiers : List ℕ) (b : ℕ),let root := [initial tiers b]
        outputs (prefixCount tiers b) root=exponentLists tiers b ∧
        after (prefixCount tiers b) root=[] ∧
        prefixCount tiers b≤(tiers.length+1)*(exponentLists tiers b).length ∧
        ∀i,(frontier (after i root)).length≤allowance tiers.length tiers.sum b := by sorry
