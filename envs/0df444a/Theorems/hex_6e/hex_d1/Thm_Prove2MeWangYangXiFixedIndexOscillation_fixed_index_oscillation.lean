-- Prove2me | Theorems.hex_6e.hex_d1.Thm_Prove2MeWangYangXiFixedIndexOscillation_fixed_index_oscillation
-- name    : Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:38:24.561511+00:00
-- url     : https://prove2.me/theorems/6ed1fd79-f944-5885-bd9d-5ac1812dbce2
-- title:
--   Infinite occurrences of each strict sign at every coefficient index
-- statement:
--   For each fixed natural index n, the sets of natural orders r for which (−1)^r Δ^r γ(n) is respectively strictly positive and strictly negative are both infinite. The coefficients match the authors’ normalization Xi(z/2)/8. [Original source](https://cfc.nankai.edu.cn/_upload/article/files/81/18/f83d37e449ebaf1b2f4141fa59be/9323c2fc-4d6a-4610-a747-1bd985a7be41.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/wang-yang/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/wang-yang/AUDIT.md)
-- source:
--   Larry X. W. Wang and Neil N. Y. Yang, author manuscript, Conjecture 1.10 and equation (1), https://cfc.nankai.edu.cn/_upload/article/files/81/18/f83d37e449ebaf1b2f4141fa59be/9323c2fc-4d6a-4610-a747-1bd985a7be41.pdf

import Definitions.hex_40.hex_40.Def_Prove2MeWangYangXiFixedIndexOscillation

open Prove2MeWangYangXiFixedIndexOscillation

open scoped BigOperators

theorem Prove2MeWangYangXiFixedIndexOscillation.fixed_index_oscillation (n : ℕ) :
    {r : ℕ | 0 < signedDifference n r}.Infinite ∧
    {r : ℕ | signedDifference n r < 0}.Infinite := by sorry
