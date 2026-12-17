-- Prove2me | Theorems.hex_ad.hex_99.Thm_Young_Hybrid_sum_offPlus_eq
-- name    : Young.Hybrid.sum_offPlus_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:32.576249+00:00
-- url     : https://prove2.me/theorems/ad99af3d-32bc-595e-826e-61cd0f8fd8a0
-- title:
--   O after Steps 14
-- statement:
--   **$O₊$ after Steps 1–4**: if $\alpha $ vanishes off $(ab, k) = 1$ (the blueprint's first reduction, which changes no $S_P$), then $\sum _q w(q/Q) qk O₊(qk) = \sum _{x, y : a_1b_2 > a_2b_1} \alpha _x \bar \alpha _y W(log(a_1b_2/a_2b_1)) \sum _{d \mid  g} \mu (d) \sum _{r : dkr \mid  D} w(D/(krQ)) (D/(kr)) k$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SInfty`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean#L528-L567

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

theorem Young.Hybrid.sum_offPlus_eq (w : YWeight) {Q T N : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    (α : ℕ × ℕ → ℂ) (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0 := by sorry
