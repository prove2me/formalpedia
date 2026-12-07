-- Prove2me | Theorems.hex_b7.hex_72.Thm_Kyprianou_Ch10_Draft_exercise_10_3_ii_extinction_probability_monotone
-- name    : Kyprianou.Ch10.Draft.exercise_10_3_ii_extinction_probability_monotone
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:10:39.198739+00:00
-- url     : https://prove2.me/theorems/b7720c3d-e3d5-5f80-a506-b89463b8386c
-- title:
--   Extinction-probability monotonicity from branching (Exercise 10.3(ii), Lemma 2 step 3)
-- statement:
--   For a continuous-state branching process, the probability that the population started from mass $1$ is extinct by time $t$ factorises over a split of the initial mass, and hence is no larger than the extinction probability from any smaller positive initial mass. Let $Y$ be a continuous-state branching process with the branching property, and write $P_t(y)$ for the probability that the population started from mass $y$ is extinct by time $t$. Then, for every time $t$ and every $0 < y \leq 1$,\n\n$$\nP_t(1) = P_t(y) \cdot P_t(1-y) \leq P_t(y).\n$$\n\nThe identity is the branching property applied to the split $1 = y + (1-y)$: the population from mass $1$ has the law of the sum of two independent copies from masses $y$ and $1-y$, and a sum of nonnegative masses is zero exactly when both summands are zero. The inequality follows since an extinction probability is at most $1$. This is the monotonicity step used in the uniform-escape argument for the size-biased transitions in Exercise 10.3(ii) of Kyprianou (2006): together with $P_t(1) \to 1$, it controls the tilted kernel uniformly on $[\delta, 1]$.\n\n**Formalization Note** Lean writes time as $\mathbb{R}_{\ge 0}$ and mass as $\mathbb{R}_{\ge 0}^{\infty}$; the extinction probability is the law of the initial mass applied to the event that the process at time $t$ equals $0$.
-- source:
--   Kyprianou (2006), Chapter 10, Exercise 10.3, part ii; Missing Lemma 2 step (3) as stated in the part-ii repair verdict (ex103-repair/partii/VERDICT.md) and the Lemma 2 solution draft (ex103-partii-lemmas/lemma2/solution_draft.lean).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Draft.exercise_10_3_ii_extinction_probability_monotone :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω), HasBranching Y → ∀ (t : Time) (y : Time),
  0 < y → y ≤ 1 →
  Y.law 1 {ω | Y.process t ω = 0} =
    Y.law y {ω | Y.process t ω = 0} * Y.law (1 - y) {ω | Y.process t ω = 0} ∧
  Y.law 1 {ω | Y.process t ω = 0} ≤
    Y.law y {ω | Y.process t ω = 0} := by sorry
