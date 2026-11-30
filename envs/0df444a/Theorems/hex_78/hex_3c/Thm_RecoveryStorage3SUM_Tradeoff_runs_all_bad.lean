-- Prove2me | Theorems.hex_78.hex_3c.Thm_RecoveryStorage3SUM_Tradeoff_runs_all_bad
-- name    : RecoveryStorage3SUM.Tradeoff.runs_all_bad
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:46:40.569679+00:00
-- url     : https://prove2.me/theorems/783cc22c-35b4-5ee6-b5dc-3f6ef6bb743a
-- title:
--   Corollary 4.11: all $J$ independent runs bad w.p. $\le(q_1+q_2)^J$
-- statement:
--   Independence across runs, used in Corollary 4.11 (simultaneous recovery), p.13.
--
--   Fix a target $c$. Call run $j\in[J]$ *bad* if it is not clean for $c$ or its $\mathrm{Recover}(r)$ does not output all of $M_r$. Let $\mathrm{Bad}_j$, $\mathrm{Uncl}_j$ and $\mathrm{NoRec}_j$ be events with
--
--   1. $\mathrm{Bad}_j\subseteq\mathrm{Uncl}_j\cup\mathrm{NoRec}_j$, where $\mathrm{Bad}_1,\dots,\mathrm{Bad}_J$ are measurable and mutually independent (the runs are drawn independently);
--   2. $\Pr[\mathrm{Uncl}_j]\le q_1$ (Lemma 4.4: a run is unclean with probability $O(1/\log^2 n)$);
--   3. $\Pr[\mathrm{NoRec}_j]\le q_2$ (Lemma 4.10: a clean run fails to recover with probability $O(1/\log n)$).
--
--   Then
--
--   $$\Pr\bigl[\text{every run is bad for }c\bigr]=\Pr\Bigl[\bigcap_{j=1}^{J}\mathrm{Bad}_j\Bigr]\le(q_1+q_2)^{J}.$$
--
--   With $q_1+q_2=O(1/\log n)$ and $J=\Theta(\log n)$ this is $n^{-\omega(1)}$, so a union bound over the $n^{O(1)}$ possible targets gives Corollary 4.11.
--
--   **Formalization Note** Independence is Mathlib's `iIndepSet`; the probability is `μ.real`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, Corollary 4.11 and its proof, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory ProbabilityTheory

/-- Corollary 4.11, p.13: for a fixed target, run `j` is bad if it is not clean for the target or
its `Recover` does not output all of `M_r`. If the runs are independent, each is unclean with
probability at most `q₁` (Lemma 4.4) and fails to recover with probability at most `q₂`
(Lemma 4.10), then no run is good with probability at most `(q₁ + q₂)^J`. -/
theorem runs_all_bad {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ℕ) (Bad Uncl NoRec : Fin J → Set Ω) (hmeas : ∀ j, MeasurableSet (Bad j))
    (hind : iIndepSet Bad μ) (hsub : ∀ j, Bad j ⊆ Uncl j ∪ NoRec j) (q1 q2 : ℝ)
    (h1 : ∀ j, μ.real (Uncl j) ≤ q1) (h2 : ∀ j, μ.real (NoRec j) ≤ q2) :
    μ.real (⋂ j, Bad j) ≤ (q1 + q2) ^ J := by sorry

end RecoveryStorage3SUM.Tradeoff
