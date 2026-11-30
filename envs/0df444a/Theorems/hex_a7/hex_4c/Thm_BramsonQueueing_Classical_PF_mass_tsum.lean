-- Prove2me | Theorems.hex_a7.hex_4c.Thm_BramsonQueueing_Classical_PF_mass_tsum
-- name    : BramsonQueueing.Classical.PF.mass_tsum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:09:28.008984+00:00
-- url     : https://prove2.me/theorems/a74cfae2-3a8c-4fde-ac1f-5e6ab7db4614
-- title:
--   Normalization of the station product-form law
-- statement:
--   Let $D$ be a valid station with class set $C(D)$ and let $\alpha_k\in[0,\infty)$ be class arrival rates. Put $m_k=\sum_{s\ge1}s\,p_k(s)\,m_k(s)$ (in the Kelly case $m_k=m^s$), $\rho=\sum_{k\in C(D)}m_k\alpha_k$ and
--
--   $$B=\sum_{n=0}^\infty\frac{\rho^n}{\prod_{i=1}^n\phi(i)} .$$
--
--   If $B<\infty$, then the product-form weights
--
--   $$\pi(x)=B^{-1}\prod_{i=1}^{n}\frac{p_{x(i)}(s(i))\,m_{x(i)}(s(i))\,\alpha_{x(i)}}{\phi(i)},\qquad x=\big((x(i),s(i),v(i))\big)_{i=1}^n,$$
--
--   of (2.20)/(2.32) sum to one over all valid queue states.
--
--   This is the normalization part of Theorems 2.7 and 2.8 of Bramson: summing over the remaining stage counts $v(i)\in\{1,\dots,s(i)\}$ produces the factor $s(i)$, so the total mass of states with $n$ jobs is $\rho^n/(B\prod_{i\le n}\phi(i))$.
--
--   **Formalization Note** `D.mass α` is the platform definition of these weights; in the Kelly case its factor `D.prob` equals one on valid jobs.
-- source:
--   Bramson, Stability of Queueing Networks (LNM 1950, 2008), Ch. 2, (2.19)-(2.20) p. 29 and (2.32) p. 34 (PDF pp. 37, 42)

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations

open scoped NNReal ENNReal
namespace BramsonQueueing.Classical

theorem PF.mass_tsum {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (hB : D.normalizer α ≠ ⊤) :
    ∑' x, D.mass α x = 1 := by sorry

end BramsonQueueing.Classical
