-- Prove2me | Theorems.hex_7c.hex_d3.Thm_RecoveryStorage3SUM_Param_pass_rate
-- name    : RecoveryStorage3SUM.Param.pass_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:32.751055+00:00
-- url     : https://prove2.me/theorems/7cd3d8dd-ec74-4870-af07-046219f75c17
-- title:
--   At least half of the attempts pass the load check (parametric)
-- statement:
--   Let $R_p\ge2$, $L\ge1$ and $\theta>0$. Suppose the expected squared load of a single partition, under a uniform prime in $[R_p,2R_p)$ and a uniform balanced partition into $L$ parts, is at most $M$, and that
--
--   $$2KM\le\theta.$$
--
--   Then some attempt (a prime together with $K$ independent balanced partitions) passes the load check with threshold $\theta$, and the passing attempts make up at least half of all attempts:
--
--   $$|\text{attempts}|\le 2\,|\text{passing attempts}|.$$
--
--   This is a parametric version of the paper's Lemma 4.3 (load check). The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.3 (load check) (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive in
theorem pass_rate (A B R : Finset ℤ) (Rp θ K L : ℕ) (M : ℝ) (hRp : 2 ≤ Rp) (hL : 1 ≤ L)
    (hθ : 0 < θ)
    (hM : unifAvg (primeSpaceP Rp ×ˢ balancedSpace A L) (fun x => (squaredLoad B R x.1 x.2 : ℝ)) ≤ M)
    (hKM : 2 * (K : ℝ) * M ≤ θ) :
    (passingAttemptsP A B R Rp θ K L).Nonempty ∧
      ((attemptSpaceP A Rp K L).card : ℝ) ≤ 2 * ((passingAttemptsP A B R Rp θ K L).card : ℝ) := by sorry

end RecoveryStorage3SUM.Param
