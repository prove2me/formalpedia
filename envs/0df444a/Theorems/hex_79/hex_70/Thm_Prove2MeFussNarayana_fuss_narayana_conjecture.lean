-- Prove2me | Theorems.hex_79.hex_70.Thm_Prove2MeFussNarayana_fuss_narayana_conjecture
-- name    : Prove2MeFussNarayana.fuss_narayana_conjecture
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:20:26.928483+00:00
-- url     : https://prove2.me/theorems/79706034-9003-5c1e-8a53-386490d7fbf7
-- title:
--   Four totally nonnegative triangles and two strictly totally positive squares
-- statement:
--   For every integer m ≥ 2, the A and B Fuss–Narayana triangles and their row reversals are totally nonnegative, and the two arrays with row index shifted by the column index are strictly totally positive. [Original source](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/wang-yang-fuss-narayana/proof.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/wang-yang-fuss-narayana/README.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/lean/Conjectures/WangYangFussNarayana.lean)
-- source:
--   Yi Wang and Arthur L. B. Yang, Total positivity of Narayana matrices, Conjecture 4.1, Discrete Mathematics 341 (2018), https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf

import Definitions.hex_e2.hex_fc.Def_Prove2MeFussNarayana

open Prove2MeFussNarayana

open scoped BigOperators

theorem Prove2MeFussNarayana.fuss_narayana_conjecture {m : ℕ} (hm : 2 ≤ m) :
    TotallyNonnegative (matB m) ∧
    TotallyNonnegative (matA m) ∧
    TotallyNonnegative (matBRev m) ∧
    TotallyNonnegative (matARev m) ∧
    IsStrictlyTotallyPos (matBSquare m) ∧
    IsStrictlyTotallyPos (matASquare m) := by sorry
