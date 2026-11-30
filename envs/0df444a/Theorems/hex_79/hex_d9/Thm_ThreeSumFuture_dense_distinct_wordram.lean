-- Prove2me | Theorems.hex_79.hex_d9.Thm_ThreeSumFuture_dense_distinct_wordram
-- name    : ThreeSumFuture.dense_distinct_wordram
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T10:06:21.572436+00:00
-- url     : https://prove2.me/theorems/79d9dc0f-44d0-4173-914b-448b4881d482
-- title:
--   A deterministic distinct-position 3SUM solver on the benchmark word-RAM for integers of linear magnitude
-- statement:
--   Fix a natural number $\kappa\le 1$ and a real exponent $r>8/5$. There is a deterministic word-RAM program which decides whether three distinct positions in an input of $n$ signed integers sum to zero whenever all input values have absolute value at most $n^\kappa$. For a sufficiently large logarithmic word width, the complete program takes $O(n^r)$ time. The word-RAM and the magnitude restriction are those of the Prove2Me 3SUM mission. The decision includes repeated input values and all input lengths.
-- source:
--   Verified dense colored producer https://prove2.me/theorems/58a3d022-68b6-5b0c-8ab1-5e5317f960ee and report writer https://prove2.me/theorems/4c190319-0273-58f2-9ba5-5c98ebeb8c01. The benchmark word-RAM, original deterministic coloring, compiler and the hybrid driver are credited to the benchmark authors and to Jionghan Wang's weighted-cache development.

import Definitions.hex_4d.hex_d0.Def_Submission_ThreeSumApsp_RunningTimes_Sec3_Theorem22_ThreeSumLayout
import Definitions.hex_22.hex_a0.Def_Submission_ThreeSumApsp_RunningTimes_FromClaims_Bounds
import Definitions.hex_6e.hex_c4.Def_Submission_ThreeSumApsp_Statements_Exponents
import Definitions.hex_5d.hex_51.Def_Submission_ThreeSum_TernaryEndBridge

theorem ThreeSumFuture.dense_distinct_wordram (κ : ℕ) (hκ : κ ≤ 1) (r : ℝ) (hr : 8/5 < r) :
    ThreeSumApsp.WordRam.SolvedInTimeAt EndStatement.ThreeSum κ r 0 := by sorry
