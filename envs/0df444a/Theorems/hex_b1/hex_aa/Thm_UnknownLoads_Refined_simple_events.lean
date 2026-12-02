-- Prove2me | Theorems.hex_b1.hex_aa.Thm_UnknownLoads_Refined_simple_events
-- name    : UnknownLoads.Refined.simple_events
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:08:51.002458+00:00
-- url     : https://prove2.me/theorems/b1aa142e-f81f-580d-8a4f-dadb5cc20793
-- title:
--   Events of the coupled construction are almost surely simple
-- statement:
--   Consider the coupled construction of Section 5.1.1: independent unit-rate Poisson processes $\mathcal N_0,\mathcal N_1,\dots$, i.i.d. uniform selection variables, and independent initial conditions, together with occupancy and threshold processes $(q_n,\ell_n)$ that almost surely solve the implicit equations (9a)–(9b) on $[0,T]$ for every $n\ge1$. The $n$-th system has the arrival process $\mathcal N^\lambda_n(t)=\mathcal N_0\big(n\int_0^t\lambda(s)\,ds\big)$ and the departure counts
--   $$
--   n\mathcal D_n(t,i)=\mathcal N_i\Big(n\int_0^t\mu i\,[q_n(s,i)-q_n(s,i+1)]\,ds\Big),\qquad i\ge1 .
--   $$
--
--   Then, with probability one, for every $n\ge1$ and every $t\in(0,T]$:
--
--   1. $\mathcal N^\lambda_n$ and each $n\mathcal D_n(i)$ jump by at most one at $t$;
--   2. $\mathcal N^\lambda_n$ and the departure counts $n\mathcal D_n(i)$, $i\ge1$, do not jump simultaneously at $t$;
--   3. two departure counts $n\mathcal D_n(i)$ and $n\mathcal D_n(i')$ with $i\neq i'$ do not jump simultaneously at $t$.
--
--   This is the probability-one property implicit in the statement on p. 25 of the source that the construction endows $(q_n,\ell_n)$ with the intended statistical behavior: events occur one at a time and each moves a single task. It is part of the definition of the set $\Gamma_0$ of good sample paths on which the pathwise arguments of Section 5.2 (Remark 2, Propositions 9 and 10, Lemmas 12 and 13) operate.
--
--   **Formalization Note** The conclusion is `System.SimpleEvents n ω` from `Def_UnknownLoads_Refined_System`, which expresses the three properties through the jumps $g(t)-g(t^-)$ of the counting paths.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Section 5.1.1, pp. 22-25 (coupled construction of sample paths; events of the construction are simple), used in the definition of Gamma_0 and Omega_T (Proposition 7, pp. 27-28)

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem simple_events (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → sys.SimpleEvents n ω := by sorry

end UnknownLoads.Refined
