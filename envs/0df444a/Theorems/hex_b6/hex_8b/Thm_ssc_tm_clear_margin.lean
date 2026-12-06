-- Prove2me | Theorems.hex_b6.hex_8b.Thm_ssc_tm_clear_margin
-- name    : ssc_tm_clear_margin
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.548595+00:00
-- url     : https://prove2.me/theorems/b68b53b2-8faf-5072-8ab8-dd1dbee38a52
-- title:
--   Erasing an exact workspace margin on one tape
-- statement:
--   The two-state machine clears b unary markers, halts at the untouched next word after exactly 2b transitions and stays within the specified interval.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, D.1, protected vertex calls

import Definitions.hex_ba.hex_24.Def_SscCallFrame

theorem ssc_tm_clear_margin (b : ℕ) (left right : List Ssc.Symbol) (pos lo hi : ℤ)
    (start : lo≤pos) (space : pos+b≤hi) (stop : right.headD .blank≠Ssc.Symbol.zero) :
    let finish := Ssc.clearCfg 0 (List.replicate b .blank++left) right (pos+b)
    Ssc.Segment Ssc.clearZeros lo hi (Ssc.clearCfg 0 left (List.replicate b .zero++right) pos) (2*b) finish ∧
      Turing.TM0.step Ssc.clearZeros finish.1=none := by sorry
