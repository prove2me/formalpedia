-- Prove2me | Theorems.hex_a9.hex_2b.Thm_Prove2MeHanSabagRationalTwoModeGap_open_gain_family
-- name    : Prove2MeHanSabagRationalTwoModeGap.open_gain_family
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:40:42.682693+00:00
-- url     : https://prove2.me/theorems/a92ba9e6-9ebb-5708-93db-104ffd3bd754
-- title:
--   The strict gap persists across the explicit interval
-- statement:
--   For every positive h with 1360/567<h²<4675/1296, the same encoder with channel gains (h,1) remains feasible and has power strictly below the sparse infimum. [Original source](https://arxiv.org/pdf/2406.17196v2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-sabag-kostina-hassibi/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/han-sabag-kostina-hassibi/ALGEBRA_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/HanSabagCounterexample.lean)
-- source:
--   Han–Sabag–Kostina–Hassibi, Conjecture 1, equations (23)–(24), later two-mode witness, https://arxiv.org/pdf/2406.17196v2

import Definitions.hex_da.hex_bd.Def_Prove2MeHanSabagRationalTwoModeGap

open Prove2MeHanSabagRationalTwoModeGap

open scoped BigOperators

theorem Prove2MeHanSabagRationalTwoModeGap.open_gain_family (h : ℝ) (hp : 0 < h) (hl : (1360 : ℝ)/567 < h^2) (hu : h^2 < (4675 : ℝ)/1296) :
    Feasible (gains h) (witnessPower h) witnessEncoder ∧
    power (witnessPower h) < sInf {r | ∃ p γ, Feasible (gains h) p γ ∧ Sparse γ ∧ r=power p} := by sorry
