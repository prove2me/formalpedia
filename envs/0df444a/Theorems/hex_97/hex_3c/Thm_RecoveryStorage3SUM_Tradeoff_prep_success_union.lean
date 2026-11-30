-- Prove2me | Theorems.hex_97.hex_3c.Thm_RecoveryStorage3SUM_Tradeoff_prep_success_union
-- name    : RecoveryStorage3SUM.Tradeoff.prep_success_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:53:53.799501+00:00
-- url     : https://prove2.me/theorems/973c9f21-affc-54a7-a9ea-0d7ab5cb5365
-- title:
--   Section 5.2: preprocessing succeeds w.p. $\ge 1-(e_1+e_2+e_3+e_4)$
-- statement:
--   The preprocessing succeeds with high probability by a union bound over its four failure modes, from Section 5.2, p.14.
--
--   Let $(\Omega,\mu)$ be a probability space and let $\mathrm{Heavy},\mathrm{Load},\mathrm{Inv},\mathrm{Rec}\subseteq\Omega$ be measurable events with
--
--   $$\mu(\mathrm{Heavy})\le e_1,\quad\mu(\mathrm{Load})\le e_2,\quad\mu(\mathrm{Inv})\le e_3,\quad\mu(\mathrm{Rec})\le e_4 .$$
--
--   Then
--
--   $$\mu\bigl(\mathrm{Heavy}^c\cap\mathrm{Load}^c\cap\mathrm{Inv}^c\cap\mathrm{Rec}^c\bigr)\ge1-(e_1+e_2+e_3+e_4).$$
--
--   The four events are the failure modes of the preprocessing:
--
--   1. some heavy value is unmarked (Lemma 4.1);
--   2. the load-check loop exhausts its $\log n$ attempts (Section 4.1);
--   3. some FN structure fails (Lemma 2.3);
--   4. some possible target has no clean run whose $\mathrm{Recover}(r)$ outputs $M_r$ (Corollary 4.11).
--
--   This is the union bound behind 'The preprocessing succeeds w.h.p following Section 4.1, Lemma 2.3 and Corollary 4.11'.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.2 ('The preprocessing succeeds w.h.p following Section 4.1, Lemma 2.3 and Corollary 4.11'), p.14

import Mathlib
open MeasureTheory

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.2, p.14 ("The preprocessing succeeds w.h.p following Section 4.1, Lemma 2.3 and
Corollary 4.11"): if the four failure events (a heavy value unmarked, Lemma 4.1; the load-check
loop exhausted, Section 4.1; an FN structure failing, Lemma 2.3; some target without a clean
recovering run, Corollary 4.11) have probabilities at most `e₁, …, e₄`, then the preprocessing
succeeds with probability at least `1 - (e₁ + e₂ + e₃ + e₄)`. -/
theorem prep_success_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Heavy Load Inv Rec : Set Ω) (hH : MeasurableSet Heavy)
    (hL : MeasurableSet Load) (hI : MeasurableSet Inv) (hR : MeasurableSet Rec)
    (e1 e2 e3 e4 : ℝ) (h1 : μ.real Heavy ≤ e1) (h2 : μ.real Load ≤ e2)
    (h3 : μ.real Inv ≤ e3) (h4 : μ.real Rec ≤ e4) :
    1 - (e1 + e2 + e3 + e4) ≤ μ.real (Heavyᶜ ∩ Loadᶜ ∩ Invᶜ ∩ Recᶜ) := by sorry

end RecoveryStorage3SUM.Tradeoff
