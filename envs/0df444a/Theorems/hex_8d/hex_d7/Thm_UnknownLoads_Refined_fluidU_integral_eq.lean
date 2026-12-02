-- Prove2me | Theorems.hex_8d.hex_d7.Thm_UnknownLoads_Refined_fluidU_integral_eq
-- name    : UnknownLoads.Refined.fluidU_integral_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:58.964303+00:00
-- url     : https://prove2.me/theorems/8dd773b6-0eb2-5421-b41f-03e3ba2cd1e0
-- title:
--   The fluid total mass solves $u(t)=u(0)+\int_0^t[\lambda(s)-\mu u(s)]\,ds$
-- statement:
--   Let $\lambda:[0,T]\to[0,C]$ be a measurable arrival-rate function, $\mu>0$, $\rho=\lambda/\mu$, and let
--
--   $$
--   u(t)=u(0)e^{-\mu t}+\int_0^t\rho(s)\,\mu e^{-\mu(t-s)}\,ds,\qquad u(0)=\sum_{i\ge1}q(0,i),
--   $$
--
--   be the fluid total mass of (4). Then $u$ is continuous on $[0,T]$ and, for every $t\in[0,T]$,
--
--   $$
--   u(t)=u(0)+\int_0^t\lambda(s)\,ds-\mu\int_0^t u(s)\,ds .
--   $$
--
--   This is the integral equation $\tilde u(t)=u(0)+\int_0^t[\lambda(s)-\mu\tilde u(s)]ds$ whose unique solution is $u$, used in the proof of Proposition 8 to identify the limit of the scaled total number of tasks $u_n$; it is the integral form of $\dot u=\lambda-\mu u$, valid without any regularity of $\lambda$ beyond measurability and boundedness.
--
--   **Formalization Note** $u$ is `LoadData.fluidU q0`, with $u(0)$ the real series $\sum_{i\ge0}q_0(i+1)$; $\int_0^t\lambda$ is `LoadData.cumRate`.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, arXiv:2012.10142v3, eq. (4) p. 14 and Appendix B, proof of Proposition 8, p. 50 ("ũ satisfies the integral equation ũ(t) = u(0) + ∫_0^t [λ(s) − µũ(s)] ds; the unique solution to this integral equation is u")

import Mathlib
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load

open MeasureTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem fluidU_integral_eq (D : LoadData) (q0 : ℕ → ℝ) :
    ContinuousOn (D.fluidU q0) (Icc 0 D.T) ∧
      ∀ t ∈ Icc 0 D.T, D.fluidU q0 t =
        D.fluidU q0 0 + D.cumRate t - D.mu * ∫ s in (0 : ℝ)..t, D.fluidU q0 s := by sorry

end UnknownLoads.Refined
