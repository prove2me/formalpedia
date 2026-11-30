-- Prove2me | Theorems.hex_9b.hex_13.Thm_StudentTeacher976_Adaptivity_normalized_size_gap_tends_to_neg_one
-- name    : StudentTeacher976.Adaptivity.normalized_size_gap_tends_to_neg_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:15:29.154146+00:00
-- url     : https://prove2.me/theorems/9b13d446-9de4-5633-8611-6792b7dad216
-- title:
--   The normalized signed size gap tends to minus one
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be any function and let $\varepsilon>0$ be real. Suppose that
--
--   $$
--   g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   Fix a positive integer $n$ and define the signed size gap
--
--   $$
--   h_n(k)=g(nk)-k.
--   $$
--
--   Then
--
--   $$
--   \lim_{k\to\infty}\frac{h_n(k)}{k}=-1.
--   $$
--
--   The limit is along natural $k$, with the signed integer gap embedded in the reals. The function $g$ is arbitrary apart from its natural-valued codomain and the upper bound. This formalizes the limiting step in Appendix A that supplies a negative endpoint for the finite crossing argument.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA p39, displayed identity h_n(k)/k=n*g(n*k)/(n*k)-1 and the argument that sublinearity makes the gap negative; p40 finite monotone crossing. Explicit limiting form of that source step under the source real-exponent upper bound.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
set_option autoImplicit false
open Filter StudentTeacher976.Adaptivity
open scoped Topology

theorem StudentTeacher976.Adaptivity.normalized_size_gap_tends_to_neg_one (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) :
    Tendsto (fun k : ℕ=>(sizeGap g n k : ℝ)/(k : ℝ)) atTop (𝓝 (-1)) := by sorry
