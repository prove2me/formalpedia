-- Prove2me | Theorems.hex_c2.hex_10.Thm_OnlineRealSampling_Exact_Aux_qvar_uniform
-- name    : OnlineRealSampling.Exact.Aux.qvar_uniform
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:53.660386+00:00
-- url     : https://prove2.me/theorems/c210970c-2a9f-5d64-a57e-02bb2ecb2ff0
-- title:
--   The variate Q is uniform
-- statement:
--   Let $M\ge1$, let $Z$ be uniform on $\{0,\dots,M-1\}$ and independent of the fair bits $B_1,B_2,\dots$, and set
--
--   $$Q=\frac{Z+\sum_{j\ge1}B_j2^{-j}}{M}.$$
--
--   Then $Q$ is uniformly distributed on $[0,1]$: for every Borel set $A\subseteq\mathbb R$, $\Pr[Q\in A]=\lambda(A\cap[0,1])$.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 5, equation (12), p. 8

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- With `Z ∼ Unif{0,…,M-1}` independent of the fair bits, `Q = (Z + ∑ B_j 2^{-j})/M` is uniform
on `[0,1]`. -/
theorem qvar_uniform (M : ℕ) (hM : 1 ≤ M) (A : Set ℝ) (hA : MeasurableSet A) :
    stepMeasure M {p | Qvar M p.1 p.2 ∈ A} = volume (A ∩ Set.Icc (0 : ℝ) 1) := by sorry
end OnlineRealSampling.Exact.Aux
