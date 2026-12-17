-- Prove2me | Theorems.hex_84.hex_51.Thm_Young_Hybrid_sum_moduliW_orthCond
-- name    : Young.Hybrid.sum_moduliW_orthCond
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:31.635496+00:00
-- url     : https://prove2.me/theorems/8451a93b-b28c-57f5-8ccd-771fa815d108
-- title:
--   Steps 2 and 4 for one pair
-- statement:
--   **Steps 2 and 4 for one pair**: the moduli sum $\sum _q w(q/Q) qk 1[orthCond]$ for an off-diagonal pair $a_1b_2 > a_2b_1$, after the congruence reduction, Möbius detection of $(q, g) = 1$, and the divisor switch $q = D/(kr)$, where $D = m_1 - m_2$: $\sum _q w(q/Q) qk 1[\ldots ] = \sum _{d \mid  g} \mu (d) \sum _{r : dkr \mid  D} w(D/(krQ)) (D/(kr)) k$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInfty`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean#L452-L526

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.sum_moduliW_orthCond (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    {x y : ℕ × ℕ} (hv : 0 < y.1 * x.2) (huv : y.1 * x.2 < x.1 * y.2)
    (hgk : Nat.Coprime (crossGcd x y) k) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        (if orthCond (q * k) x y then 1 else 0) =
      ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
        ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
          (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
            ((crossDiff x y / (k * r) * k : ℕ) : ℂ) := by sorry
