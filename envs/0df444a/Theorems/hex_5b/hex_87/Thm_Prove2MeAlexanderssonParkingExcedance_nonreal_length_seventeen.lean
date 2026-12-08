-- Prove2me | Theorems.hex_5b.hex_87.Thm_Prove2MeAlexanderssonParkingExcedance_nonreal_length_seventeen
-- name    : Prove2MeAlexanderssonParkingExcedance.nonreal_length_seventeen
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:25:54.466505+00:00
-- url     : https://prove2.me/theorems/5b87cb1a-ef3a-511c-bf92-e14287310872
-- title:
--   The actual parking-word enumerator has a nonreal root
-- statement:
--   With every parking word of length 17 counted once and weighted by z to the number of positions i with a_i>i, its enumerator vanishes at a complex number with nonzero imaginary part. [Original source](https://www.symmetricfunctions.com/realRootedOpenProblems.htm) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-parking-excedance/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-parking-excedance/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/alexandersson-parking-excedance/FORMALIZATION.md)
-- source:
--   Per Alexandersson’s real-rooted open-problem list, parking-function excedances, https://www.symmetricfunctions.com/realRootedOpenProblems.htm

import Definitions.hex_6e.hex_85.Def_Prove2MeAlexanderssonParkingExcedance

open Prove2MeAlexanderssonParkingExcedance

open scoped BigOperators

theorem Prove2MeAlexanderssonParkingExcedance.nonreal_length_seventeen :
    ∃ z : ℂ, (excedancePolynomial 17).eval z=0 ∧ z.im ≠ 0 := by sorry
