-- Prove2me | Theorems.hex_be.hex_a9.Thm_RecoveryStorage3SUM_Param_lemma_4_1
-- name    : RecoveryStorage3SUM.Param.lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:41:45.343691+00:00
-- url     : https://prove2.me/theorems/bea9a90e-2711-4757-89ec-86ae1047facc
-- title:
--   Every $\tau$-heavy value is marked w.h.p. (parametric)
-- statement:
--   Let $A,B$ be finite sets of integers with $|A|=|B|=n$, let $\tau\ge1$ and $s\le n$ be integers, and let $R$ be a uniformly random subset of $A$ of size $s$. Then
--
--   $$\Pr_R\bigl[\text{some }\tau\text{-heavy value is not in }R+B\bigr]\le n^2\,e^{-\tau s/n}.$$
--
--   Here $c$ is $\tau$-heavy if $\mathrm{count}(c)=|\{(a,b)\in A\times B:a+b=c\}|$ is positive and at least $\tau$.
--
--   This is a parametric version of the paper's Lemma 4.1. The real-valued parameters are replaced by integer parameters that a word RAM can compute, and every constant is uniform over all parameter values satisfying the hypotheses.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, §4 Lemma 4.1 (pp. 9–13), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param

set_option autoImplicit false

namespace RecoveryStorage3SUM.Param

open RecoveryStorage3SUM.Adaptive in
theorem lemma_4_1 (A B : Finset ℤ) (τ s : ℕ) (hB : B.card = A.card) (hτ : 1 ≤ τ) (hs : s ≤ A.card) :
    unifProb (sampleSpaceP A s) (fun R => ¬ HeavyCoveredP A B R τ) ≤
      (A.card : ℝ) ^ 2 * Real.exp (-((τ : ℝ) * s / (A.card : ℝ))) := by sorry

end RecoveryStorage3SUM.Param
