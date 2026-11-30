-- Prove2me | Theorems.hex_76.hex_3c.Thm_LL_Decomp1535a_ternaryAbove_of_weighted
-- name    : LL_Decomp1535a.ternaryAbove_of_weighted
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-10-30T14:20:04.317452+00:00
-- url     : https://prove2.me/theorems/763c13b4-6ebd-40db-a550-52e972a514e6
-- title:
--   Weighted statement implies ternary statement
-- statement:
--   For every real $C$, if $R_3(N)>0$ holds for every odd natural number $N$ with $C\le N$, then every odd natural number $n$ with $C\le n$ is a sum of three primes.
-- source:
--   Liu and Wang 2002, p. 145, eq. 3.9

import Mathlib
import Definitions.hex_f3.hex_9d.Def_LL_Decomp1535a_IsTernarySum
import Definitions.hex_79.hex_e3.Def_LL_Decomp1535a_R3
import Definitions.hex_e4.hex_e4.Def_LL_Decomp1535a_ChenWangWeighted
import Definitions.hex_73.hex_df.Def_LL_Decomp1535a_TernaryAbove

open MeasureTheory

namespace LL_Decomp1535a
theorem ternaryAbove_of_weighted {C : ℝ} (h : ChenWangWeighted C) : TernaryAbove C := by sorry
end LL_Decomp1535a
