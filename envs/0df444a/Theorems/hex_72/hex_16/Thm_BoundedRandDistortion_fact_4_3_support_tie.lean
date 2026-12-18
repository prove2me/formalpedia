-- Prove2me | Theorems.hex_72.hex_16.Thm_BoundedRandDistortion_fact_4_3_support_tie
-- name    : BoundedRandDistortion.fact_4_3_support_tie
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:35.227481+00:00
-- url     : https://prove2.me/theorems/7216368e-2129-5345-bc67-9cf48efdcbfd
-- title:
--   Fact 4.3 — candidates in the support tie with the Maximal Lottery
-- statement:
--   For every Maximal Lottery $D_{ML}$ and every $j$ with $D_{ML}(j)>0$: $s_{D_{ML}\succ j}=s_{j\succ D_{ML}}=\frac12$.
--
--   Differences from the source:
--   - reading: s_{i≻D}, s_{D≻D′} literally average the indicator 1[i ≻_v j], which is 0 for i = j → lottery fractions average s_{i≻j} with the stipulated s_{j≻j} = 1/2 (sCandLot, sLotCand, sLot); reason: the paper stipulates s_{j≻j} = 1/2 (PDF 7) and uses it inside lottery fractions (s_{D≻D} = 1/2, PDF 28; proof of Fact 4.3, PDF 21; value 1/2 of the constant-sum Condorcet game)
-- source:
--   arXiv:2602.08871v2, Fact 4.3, p. 19 (PDF 21)

import Definitions.hex_c5.hex_62.Def_BoundedRandDistortion_IsMaximalLottery

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Fact 4.3 (PDF p. 21). For a Maximal Lottery `D_ML` and every `j ∈ Supp(D_ML)`:
`s_{D_ML ≻ j} = s_{j ≻ D_ML} = 1/2`. -/
theorem fact_4_3_support_tie {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (D : C → ℝ) (hD : IsMaximalLottery E D) (j : C) (hj : 0 < D j) :
    sLotCand E D j = 1 / 2 ∧ sCandLot E j D = 1 / 2 := by sorry

end BoundedRandDistortion
