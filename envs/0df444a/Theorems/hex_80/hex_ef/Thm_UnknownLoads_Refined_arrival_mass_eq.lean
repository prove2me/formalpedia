-- Prove2me | Theorems.hex_80.hex_ef.Thm_UnknownLoads_Refined_arrival_mass_eq
-- name    : UnknownLoads.Refined.arrival_mass_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:45:26.043283+00:00
-- url     : https://prove2.me/theorems/80ef0df8-d60f-5c7c-8f37-51bdeca18258
-- title:
--   Arrivals add up to $\mathcal N^\lambda_n/n$: $\sum_{i=1}^{B_T}\mathcal A_n(t,i)=\frac1n\mathcal N^\lambda_n(t)$ while $q_n(B_T+1)=0$, $\ell_n\le B_T$
-- statement:
--   Fix an outcome $\omega$ and $n$, and suppose that $(q_n,\ell_n)$ solves the implicit equations (9a)–(9b) on $[0,T]$ at $\omega$. Suppose moreover that for some $B_T\in\mathbb N$
--
--   $$
--   q_n(t,B_T+1)=0\quad\text{and}\quad \ell_n(t)\le B_T\qquad\text{for all } t\in[0,T],
--   $$
--
--   as in property (11) of Proposition 7. Then for every $t\in[0,T]$:
--
--   1. $\mathcal A_n(t,i)=0$ and $\mathcal D_n(t,i)=0$ for all $i>B_T$;
--   2. the arrival counting processes add up to the scaled number of arrivals,
--
--   $$
--   \sum_{i=1}^{B_T}\mathcal A_n(t,i)=\frac1n\,\mathcal N^\lambda_n(t).
--   $$
--
--   This is the identity $u_n(t)=u_n(0)+\sum_{i}[\mathcal A_n(t,i)-\mathcal D_n(t,i)]=u_n(0)+\frac1n\mathcal N^\lambda_n(t)-\sum_i\mathcal D_n(t,i)$ used at the start of the proof of Proposition 8 (Appendix B): every arriving task is sent to exactly one column, and no column beyond $B_T$ ever receives or loses a task.
--
--   **Formalization Note** $\mathcal A_n$, $\mathcal D_n$ and $\mathcal N^\lambda_n$ are `System.arr`, `System.dep` and `Primitives.arrivals`; the routing at the $j$-th arrival uses the left limits $q_n(\tau_{n,j}^-)$, $\ell_n(\tau_{n,j}^-)$, which exist because the paths are càdlàg and the arrival epochs lie in $(0,t]$.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, arXiv:2012.10142v3, Appendix B, proof of Proposition 8, p. 50 (first display: u_n(t) = Σ_{i≤B'_T} q_n(t,i) = u_n(0) + Σ[A_n(t,i) − D_n(t,i)] = u_n(0) + N^λ_n(t)/n − Σ D_n(t,i)); routing indicators r_ij from Section 5.1.1, p. 23

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem arrival_mass_eq (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α) (ω : Ω) (n : ℕ)
    (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (BT : ℕ)
    (hB : ∀ t ∈ Icc 0 D.T, sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT) :
    ∀ t ∈ Icc 0 D.T, (∀ i, BT < i → sys.arr n ω t i = 0 ∧ sys.dep n ω t i = 0) ∧
      ∑ i ∈ Finset.Icc 1 BT, sys.arr n ω t i = (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) := by sorry

end UnknownLoads.Refined
