-- Prove2me | Theorems.hex_af.hex_4c.Thm_Prove2MeChaudharyKhmiriMazhouda_li_difference
-- name    : Prove2MeChaudharyKhmiriMazhouda.li_difference
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:15:24.782802+00:00
-- url     : https://prove2.me/theorems/af4c9ce7-89d2-5db8-99dd-87b0f3bd8dc2
-- title:
--   The symmetric zero-cutoff difference has real part below −3/2
-- statement:
--   For the completed primitive modulo-three Dirichlet function shifted by 8i, the symmetric-cutoff real part of the difference between its second and first Li sums converges to a real number strictly less than −3/2. [Original source](https://files.ele-math.com/articles/jca-28-07.pdf#page=10) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chaudhary-khmiri-mazhouda/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chaudhary-khmiri-mazhouda/AUDIT.md)
-- source:
--   Chaudhary, Khmiri and Mazhouda, A note on the behavior of the Li coefficients for automorphic L-functions, p. 116, https://files.ele-math.com/articles/jca-28-07.pdf#page=10

import Definitions.hex_c9.hex_fd.Def_Prove2MeChaudharyKhmiriMazhouda

open Prove2MeChaudharyKhmiriMazhouda

open scoped BigOperators

theorem Prove2MeChaudharyKhmiriMazhouda.li_difference :
    ∃ L : ℝ, L < -(3 : ℝ)/2 ∧
      Filter.Tendsto (fun T : ℝ => (liCutoff 2 T-liCutoff 1 T).re)
        Filter.atTop (nhds L) := by sorry
