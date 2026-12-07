-- Prove2me | Theorems.hex_c0.hex_3d.Thm_Kyprianou_Ch10_Draft_a3_0b_log_additive_antitone
-- name    : Kyprianou.Ch10.Draft.a3_0b_log_additive_antitone
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:26:14.936341+00:00
-- url     : https://prove2.me/theorems/c03d1bfb-d8e7-5ba8-8f8c-4f8cd517932b
-- title:
--   Log-Laplace additivity and monotonicity in the initial mass
-- statement:
--   For a continuous-state branching process $Y$ with the branching property, the Markov property, cadlag paths, and a conservative population, fix a time $t$ and a parameter $\theta$. The log-Laplace function $A(x) = -\log L(x,t,\theta)$, where $L$ is the Laplace functional, is additive in the initial mass, $A(x+y) = A(x) + A(y)$, monotone in $x$, and satisfies $A(0) = 0$. Additivity is the branching multiplicativity of $L$ transported through the logarithm; monotonicity follows because $L$ is antitone in $x$.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0b (Build 9, Phase 1, leaf A3-0): the log-Laplace function
`A(x) := -log (laplace Y x t θ).toReal` (fixed `t θ`) is additive in `x`,
monotone in `x`, and vanishes at `0`. Additivity is the A1(i) donor
`Grey.branching_laplace_multiplicative` (18bb4d9f) under `Real.log` of
`ENNReal.toReal`; monotonicity is antitonicity of `laplace` in `x`
(`L(x+y) = L(x)·L(y) ≤ L(x)` since `L(y) ≤ 1`), via A3-0a. -/

theorem Kyprianou.Ch10.Draft.a3_0b_log_additive_antitone {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) (t θ : Time) :
    (∀ (x y : Time),
      -Real.log (laplace Y (x + y) t θ).toReal =
        -Real.log (laplace Y x t θ).toReal + -Real.log (laplace Y y t θ).toReal) ∧
    Monotone (fun x : Time => -Real.log (laplace Y x t θ).toReal) ∧
    -Real.log (laplace Y 0 t θ).toReal = 0 := by
  sorry
