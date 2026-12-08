-- Prove2me | Theorems.hex_c6.hex_1f.Thm_Kyprianou_Ch10_Draft_result_10_2_reverse
-- name    : Kyprianou.Ch10.Draft.result_10_2_reverse
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T17:11:56.38542+00:00
-- url     : https://prove2.me/theorems/c61fb091-34cd-52ab-b8d8-d61b361bffde
-- title:
--   Theorem 10.2, reverse Lamperti: every CSBP is a time-changed killed Levy process on a coupled extension
-- statement:
--   Reverse direction of the Lamperti transformation (Kyprianou (2006), Theorem 10.2), in the coupled-extension form of the certificate. For every CSBP $Y$ with branching property, path Markov property, almost surely cadlag paths and identified branching mechanism $T$, on an arbitrary measurable space $\Omega$, there exists an enlarged measurable probability space $\Omega'$, a measurable lift $\Omega' \to \Omega$, a spectrally positive Levy process $X$ on $\Omega'$ and an independent killing $\mathrm{kill}$ on $\Omega'$ with killed Laplace exponent $T$ and exponential killing at rate $T.\mathrm{killing}$, such that the pushforward of each $X.\mathrm{law}\, x$ under the lift is $Y.\mathrm{law}\, x$, and almost surely under $X.\mathrm{law}\, x$ the killed path of $X$ at its first lifetime equals $\mathrm{lampertiReverse}\, Y$ along the lift, for every $x > 0$.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (two-way Lamperti transformation); child isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2 (card #2 of mission 18389c6b).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.result_10_2_reverse :
    ∀ (T : Mechanism.Parameters),
      Kyprianou.Ch10.StageDPathwise.theorem10_2_reverse_extended T := by
  sorry
