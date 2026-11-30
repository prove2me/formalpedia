-- Prove2me | Theorems.hex_71.hex_d3.Thm_StudentTeacher976_Adaptivity_least_monotone_uniform_input_size_conversion
-- name    : StudentTeacher976.Adaptivity.least_monotone_uniform_input_size_conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:59:36.587765+00:00
-- url     : https://prove2.me/theorems/71d3bf7b-0045-5a65-aaf8-e4008e8b8340
-- title:
--   Least uniform size conversion preserves monotonicity and growth
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be nondecreasing and polynomial-time computable on unary lengths. Assume that for some real $\varepsilon>0$,
--
--   $$
--   1\le g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   There are a constant $d$ and unary polynomial-time functions $p,m$ such that, for every $n\ge0$,
--
--   $$
--   1\le p(n)\le(n+1)^d,\qquad m(n)=n\,p(n).
--   $$
--
--   The function $p$ is nondecreasing and $m$ is strictly increasing. For every positive $n$,
--
--   $$
--   g(n)\le p(n)=g(m(n)),\qquad
--   p(n)=\min\{k\ge1:k=g(nk)\}.
--   $$
--
--   If $g$ grows eventually beyond every constant, then $p$ does also. No unboundedness assumption on $g$ is needed for the other conclusions. No fixed-point equation is asserted at $n=0$.
--
--   This strengthens Appendix A's exact size conversion with a canonical least choice, monotonicity of the selected width, strict growth of the raw construction length, and preservation of eventual unboundedness. Both functions retain actual uniform polynomial-time realizations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA pp39–40, exact equations m=n*p(n), p(n)=g(m), signed size gap and discrete monotone crossing. Derived least-scan strengthening of the source conversion, reusing the proved polynomial endpoint, finite crossing and native uniform scan realization.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.least_monotone_uniform_input_size_conversion (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by sorry
