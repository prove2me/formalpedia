-- Prove2me | Theorems.hex_cd.hex_95.Thm_RamanujanLiftTower136_Tower_compatible_random_walks
-- name    : RamanujanLiftTower136.Tower.compatible_random_walks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:04:48.289861+00:00
-- url     : https://prove2.me/theorems/cd955fef-a863-504a-86b5-8cd63f5b2480
-- title:
--   §8.1: walks at level $n+1$ project exactly to level $n$; $W_{n+1}^kJ_n=J_nW_n^k$
-- statement:
--   This formalizes Section 8.1, "Exactly compatible random walks", in the generality of a label-preserving covering.
--
--   **Setting.** Let $f_1,\dots,f_d$ be the neighbor maps of a graph on $V$ and $g_1,\dots,g_d$ those of a graph on $W$. Let $\rho:W\to V$ be label-preserving, i.e. $\rho(g_j(v))=f_j(\rho(v))$ for all $j$ and $v$. For the tower, $\rho=\mathrm{red}_n$ is reduction from $\mathbb Z/2^{n+1}$ to $\mathbb Z/2^n$. Let
--   $$(W_Vh)(t)=\frac1d\sum_{j}h(f_j(t)),\qquad (W_Wh)(v)=\frac1d\sum_j h(g_j(v))$$
--   be the random-walk operators, and $Jh=h\circ\rho$ the pullback.
--
--   **Statement.**
--
--   1. **Shared label choices couple the walks.** For every sequence of edge labels $j_1,\dots,j_k$ and every $v\in W$,
--   $$\rho\big(g_{j_k}\cdots g_{j_1}(v)\big)=f_{j_k}\cdots f_{j_1}(\rho(v)).$$
--   So a walk generated at the fine level projects exactly onto the coarse walk driven by the same labels.
--
--   2. **Exact compatibility of all powers.** For every $k\ge0$,
--   $$W_W^k\,J=J\,W_V^k ,$$
--   which iterates (8.1).
--
--   3. **Uniform reductions.** Every fiber of the reduction $\mathbb Z/2^{n+1}\to\mathbb Z/2^n$ has exactly two elements. Hence a uniformly random fine-level vertex has a uniformly random reduction.
--
--   **Formalization Note** Label sequences are lists folded from the left. The reduction is `ZMod.castHom` along $2^n\mid 2^{n+1}$.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 8.1: 'W_{n+1} J_n = J_n W_n (8.1) ... Thus a walk generated at level n + 1 projects to exactly the level-n walk ... Sharing the edge-label choices gives an explicit coupling across all levels. A uniformly random fine-level vertex has a uniformly random reduction, since every fiber has size two.'

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic

namespace RamanujanLiftTower136.Tower
theorem compatible_random_walks :
    (∀ {V W : Type} {d : ℕ} (f : Fin d → V → V) (g : Fin d → W → W) (ρ : W → V),
      (∀ j v, ρ (g j v) = f j (ρ v)) →
      (∀ (js : List (Fin d)) (v : W),
        ρ (js.foldl (fun x j => g j x) v) = js.foldl (fun x j => f j x) (ρ v)) ∧
      (∀ (k : ℕ) (h : V → ℝ),
        (fun H : W → ℝ => fun v => (∑ j, H (g j v)) / d)^[k] (h ∘ ρ) =
          ((fun H : V → ℝ => fun t => (∑ j, H (f j t)) / d)^[k] h) ∘ ρ)) ∧
    (∀ (n : ℕ) (y : ZMod (2 ^ n)),
      (Finset.univ.filter (fun x : ZMod (2 ^ (n + 1)) =>
        ZMod.castHom (pow_dvd_pow 2 n.le_succ) (ZMod (2 ^ n)) x = y)).card = 2) := by sorry
end RamanujanLiftTower136.Tower
