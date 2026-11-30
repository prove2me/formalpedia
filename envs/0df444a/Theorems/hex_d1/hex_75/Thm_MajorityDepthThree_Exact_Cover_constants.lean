-- Prove2me | Theorems.hex_d1.hex_75.Thm_MajorityDepthThree_Exact_Cover_constants
-- name    : MajorityDepthThree.Exact.Cover.constants
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:17.237063+00:00
-- url     : https://prove2.me/theorems/d175a82c-b6f6-483f-bb8c-077aa52c3e0b
-- title:
--   Numerical constants of the covering argument
-- statement:
--   Numerical facts about the constants $p=\sqrt{3/2}$, $r=p/2$, $q=1/p$, $c_0=1$, $c_1=1/(2-q)$, $c_2=c_1^2$, $c_3=r$, $\beta=(1+q)/2$ and the budget $b(k)$:
--
--   $$q^2=\tfrac23,\quad pq=1,\quad rq=\tfrac12,\quad 0.8164<q<0.8165,\quad 1.2247<p<1.2248,$$
--
--   $$\tfrac12<c_3<c_2<c_1<c_0=1,\qquad 0<\beta<1,$$
--
--   and $b$ is antitone with $\frac12<b(k)\le1$, $b(0)=1$, $b(1)=c_1$, $b(2)=c_2$, $b(k)=c_3$ for $k\ge3$ (Section 5, display before Theorem 5.15).
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.16, constants before Theorem 5.15

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem constants :
    q ^ 2 = 2 / 3 ∧ p * q = 1 ∧ r * q = 1 / 2 ∧ r = p / 2 ∧ 0 < q ∧ 0 < p ∧ 0 < r ∧
    (0.8164 : ℝ) < q ∧ q < 0.8165 ∧ (1.2247 : ℝ) < p ∧ p < 1.2248 ∧
    c₀ = 1 ∧ c₁ = 1 / (2 - q) ∧ c₂ = c₁ ^ 2 ∧ c₃ = r ∧
    (1 / 2 : ℝ) < c₃ ∧ c₃ < c₂ ∧ c₂ < c₁ ∧ c₁ < c₀ ∧
    isoFactor = (1 + q) / 2 ∧ 0 < isoFactor ∧ isoFactor < 1 ∧
    (∀ k, 1 / 2 < coverBudget k ∧ coverBudget k ≤ 1) ∧
    (∀ k l, k ≤ l → coverBudget l ≤ coverBudget k) ∧
    coverBudget 0 = 1 ∧ coverBudget 1 = c₁ ∧ coverBudget 2 = c₂ ∧
    (∀ k, 3 ≤ k → coverBudget k = c₃) := by sorry

end MajorityDepthThree.Exact.Cover
