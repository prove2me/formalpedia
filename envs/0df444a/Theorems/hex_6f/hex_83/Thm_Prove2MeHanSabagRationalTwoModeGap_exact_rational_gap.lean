-- Prove2me | Theorems.hex_6f.hex_83.Thm_Prove2MeHanSabagRationalTwoModeGap_exact_rational_gap
-- name    : Prove2MeHanSabagRationalTwoModeGap.exact_rational_gap
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:40:31.546266+00:00
-- url     : https://prove2.me/theorems/6f830f1c-33ed-5f35-b0c4-44a8adf1f0aa
-- title:
--   The actual rational encoder beats the exact infimum of all sparse encoders
-- statement:
--   At channel gains (7/4,1), the explicit rational encoder and power satisfy the positivity constraints. Their trace is 23825/22491, while the infimum trace over all feasible encoders with one nonzero per column is exactly 481/441. [Original source](https://arxiv.org/pdf/2406.17196v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-sabag-kostina-hassibi/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-sabag-kostina-hassibi/ALGEBRA_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HanSabagCounterexample.lean)
-- source:
--   Han–Sabag–Kostina–Hassibi, Conjecture 1, equations (23)–(24), later two-mode witness, https://arxiv.org/pdf/2406.17196v2

import Definitions.hex_da.hex_bd.Def_Prove2MeHanSabagRationalTwoModeGap

open Prove2MeHanSabagRationalTwoModeGap

open scoped BigOperators

theorem Prove2MeHanSabagRationalTwoModeGap.exact_rational_gap :
    let h := gains (7/4)
    let p := witnessPower (7/4)
    Feasible h p witnessEncoder ∧ power p=23825/22491 ∧
    IsGLB {r | ∃ p' γ, Feasible h p' γ ∧ Sparse γ ∧ r=power p'} (481/441 : ℝ) ∧
    power p < 481/441 := by sorry
