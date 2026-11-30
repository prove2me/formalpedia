-- Prove2me | Theorems.hex_50.hex_d7.Thm_StudentTeacher976_Adaptivity_explicit_exponent_uniform_input_size_conversion
-- name    : StudentTeacher976.Adaptivity.explicit_exponent_uniform_input_size_conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:05:06.949263+00:00
-- url     : https://prove2.me/theorems/50d70d5b-4825-52db-84b2-47f7a567fc6f
-- title:
--   Uniform exact size conversion with an explicit exponent bound
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing and polynomial-time computable on unary lengths. Suppose that for some real $\varepsilon>0$,
--
--   $$
--   1\le g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   There exist a constant $d$ and unary polynomial-time functions $p,m$ with
--
--   $$
--   1\le p(n)\le(n+1)^d,\qquad m(n)=n\,p(n)\qquad(n\ge0).
--   $$
--
--   The width $p$ is nondecreasing and the raw length $m$ is strictly increasing. For every positive $n$,
--
--   $$
--   g(n)\le p(n)=g(m(n)),\qquad
--   p(n)=\min\{k\ge1:k=g(nk)\},
--   $$
--
--   and the exponent in the source bound gives the explicit estimate
--
--   $$
--   p(n)\le n^{(1-\varepsilon)/\varepsilon}.
--   $$
--
--   If $g$ eventually exceeds every constant, then $p$ does also. No extra restriction on $\varepsilon$ or unboundedness assumption is required for the other conclusions. No fixed-point or explicit real-power estimate is asserted at length zero.
--
--   This is a quantitative strengthening of Appendix A's uniform exact size conversion. Its polynomial-time realization, canonical least choice and exact raw lengths are retained.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40, equations p(n)=g(n*p(n)), h_n(k)=g(n*k)-k and the sublinear size-gap estimate. Derived explicit exponent bound at a positive fixed point, combined with the proved least uniform conversion.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.explicit_exponent_uniform_input_size_conversion (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      (∀n : ℕ,0<n → (p n : ℝ)≤(n : ℝ)^((1-ε)/ε)) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by sorry
