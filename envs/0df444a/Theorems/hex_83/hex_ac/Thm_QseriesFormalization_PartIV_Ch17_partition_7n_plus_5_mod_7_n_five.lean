-- Prove2me | Theorems.hex_83.hex_ac.Thm_QseriesFormalization_PartIV_Ch17_partition_7n_plus_5_mod_7_n_five
-- name    : QseriesFormalization.PartIV.Ch17.partition_7n_plus_5_mod_7_n_five
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-23T09:39:53.144149+00:00
-- url     : https://prove2.me/theorems/83acedf9-7d47-4fc7-834a-3b6012f84ceb
-- title:
--   Numerical check: $p(7\cdot 5+5)\equiv 0 \pmod{7}$ (case $n=5$)
-- statement:
--   Let $p(n)$ be the number of partitions of $n$ (`partitionCount`). The statement asserts the single case $n=5$ of Ramanujan's congruence $p(7n+5)\equiv0\pmod{7}$:
--   $$p(7\cdot 5+5)=p(40)\equiv 0 \pmod{7},$$
--   stated as `partitionCount (7 * 5 + 5) % 7 = 0`; here $p(40)=37338$. This is a finite numerical check supporting the partition congruences of Chapter 17; it is not the general congruence.
-- source:
--   Lean formalization (Xiang Huang) of Hei-Chi Chan, An Invitation to q-Series: From Jacobi's Triple Product Identity to Ramanujan's "Most Beautiful Identity" (World Scientific, 2011), Chapter 17. Lean source: https://github.com/xiangyazi24/invitation-to-qseries-lean/blob/5df34b280b6a9c4a68ab09105b4e5d3c7bbe88d1/QseriesFormalization/Chapter17_HigherCases.lean#L112-L116

import Definitions.hex_bf.hex_b9.Def_QseriesFormalization_DefCoreQSeries
import Mathlib
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Partition.GenFun
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Chapter 17 — Ramanujan congruences at higher `n`

Companion file to `Chapter17.lean`.  With `partitionCount 12..22` now
proved unconditionally (`Chapter01_PartitionCount{12..22}.lean`), we can
extend Chan §17's verified `5∣p(5n+4)`, `7∣p(7n+5)`, `11∣p(11n+6)`
congruences from the n=0 and n=1 cases (in `Chapter17.lean`) to several
larger `n`:

| Family | New `n` | Witness |
|--------|---------|---------|
| 5 ∣ p(5n+4) | n=2 | p(14) = 135 = 27·5 |
| 5 ∣ p(5n+4) | n=3 | p(19) = 490 = 98·5 |
| 7 ∣ p(7n+5) | n=1 | p(12) = 77 = 11·7 |
| 7 ∣ p(7n+5) | n=2 | p(19) = 490 = 70·7 |
| 11 ∣ p(11n+6) | n=1 | p(17) = 297 = 27·11 |

Each is proved unconditionally by `simp` on the relevant
`partitionCount_N` value plus `decide` on the divisibility. -/

open QseriesFormalization

open QseriesFormalization.Ch01 (partitionCount)

/-! ## Mod-5 family: `5 ∣ p(5n+4)` -/

/-! ## Mod-7 family: `7 ∣ p(7n+5)` -/

theorem QseriesFormalization.PartIV.Ch17.partition_7n_plus_5_mod_7_n_five :
    partitionCount (7 * 5 + 5) % 7 = 0 := by sorry
