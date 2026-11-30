-- Prove2me | Theorems.hex_81.hex_15.Thm_Hall_fractional_supply_demand
-- name    : Hall.fractional_supply_demand
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:34.852368+00:00
-- url     : https://prove2.me/theorems/8115959a-03f2-5d9e-b80d-66e76d0d320c
-- title:
--   Fractional Hall theorem (bipartite supply–demand theorem)
-- statement:
--   This is the fractional form of Hall's theorem, the bipartite case of Gale's supply–demand theorem.
--
--   Let $X$ and $Y$ be finite sets and $\Gamma\subseteq X\times Y$ a relation. Write $N(F)=\{y:\exists x\in F,\ (x,y)\in\Gamma\}$ for the neighbourhood of $F\subseteq X$. Let $b:Y\to\mathbb R_{\ge0}$ satisfy
--
--   1. $\sum_{y\in Y}b(y)=|X|$;
--   2. Hall's condition $|F|\le b(N(F))$ for every $F\subseteq X$.
--
--   Then there is a fractional perfect assignment: a matrix $c:X\times Y\to\mathbb R_{\ge0}$ with $c(x,y)=0$ for $(x,y)\notin\Gamma$, and
--   $$
--   \sum_{y}c(x,y)=1\quad(x\in X),\qquad \sum_{x}c(x,y)=b(y)\quad(y\in Y).
--   $$
--
--   Each $x\in X$ demands one unit, each $y$ can supply $b(y)$ units, and goods move only along $\Gamma$. Hall's condition is obviously necessary, and the theorem says it is also sufficient, without any integrality assumption on $b$. In the directed minimum cut paper it is the fractional version of the perfect-matching step of Claim 4.2, with $X=E(T)$, $Y=E$, $\Gamma=\{(f,e): f\in P_T(e)\}$ and $b=h$. It is the key ingredient of the converse of Claim 4.1.
--
--   This is the bipartite special case of Gale's theorem for general networks (`FlowsNetworks.Feasibility.supply_demand_theorem`), stated in the transport form most convenient for applications.
-- source:
--   Gale's supply-demand theorem in its bipartite (fractional Hall) form, e.g. Schrijver, Combinatorial Optimization, Vol. A, Corollary 21.1a / Theorem 11.1 (fractional perfect matchings); used in Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3 (Hall's condition for H_{R,T}, p. 7) in its fractional form (converse of Claim 4.1); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
open Classical

namespace Hall

theorem fractional_supply_demand {X Y : Type} [Fintype X] [Fintype Y] (Γ : X → Y → Prop)
    (b : Y → ℝ) (b0 : ∀ y, 0 ≤ b y) (htot : ∑ y, b y = Fintype.card X)
    (hall : ∀ F : Finset X, (F.card : ℝ) ≤ ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, Γ x y), b y) :
    ∃ c : X → Y → ℝ, (∀ x y, 0 ≤ c x y) ∧ (∀ x y, ¬ Γ x y → c x y = 0) ∧
      (∀ x, ∑ y, c x y = 1) ∧ (∀ y, ∑ x, c x y = b y) := by sorry

end Hall
