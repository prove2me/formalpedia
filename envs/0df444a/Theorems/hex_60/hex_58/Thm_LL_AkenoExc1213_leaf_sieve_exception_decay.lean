-- Prove2me | Theorems.hex_60.hex_58.Thm_LL_AkenoExc1213_leaf_sieve_exception_decay
-- name    : LL_AkenoExc1213.leaf_sieve_exception_decay
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-12T21:00:11.673765+00:00
-- url     : https://prove2.me/theorems/60582d85-9196-5899-aa2a-d706e2fbdd27
-- title:
--   Exceptional set of the $P_{13}$ Goldbach form is $O(Xe^{-(\log X)^{1/100}})$
-- statement:
--   There are real constants $C\ge0$ and $X_0\ge2$ such that for every real $X\ge X_0$, the number of integers $N$ with $X/2<N\le X$ and $6\mid N$ that are not of the form $N=p_1+p_2$ with $p_1,p_2$ prime and $2p_1p_2+1\in P_{13}$ is at most $C\,X\exp\big(-(\log X)^{1/100}\big)$.
-- source:
--   M. Akeno, arXiv:2606.29559, 2026, Theorem 1.3, analytic step via Lemmas 4.5 and 4.6

import Mathlib
import Definitions.hex_9a.hex_db.Def_LL_AkenoExc1213_InP
import Definitions.hex_bb.hex_5b.Def_LL_AkenoExc1213_excCount
import Definitions.hex_a4.hex_26.Def_LL_AkenoExc1213_ProdForm

open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt

namespace LL_AkenoExc1213
theorem leaf_sieve_exception_decay :
    ∃ (C X₀ : ℝ), 0 ≤ C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      (excCount (fun N => 6 ∣ N) (ProdForm 13) X : ℝ) ≤
        C * X * Real.exp (-(Real.log X) ^ ((1 : ℝ) / 100)) := by sorry
end LL_AkenoExc1213
