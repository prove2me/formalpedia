-- Prove2me | Theorems.hex_96.hex_53.Thm_ProperEqExtensive_Sec3_partX_vertex_pm1
-- name    : ProperEqExtensive.Sec3.partX_vertex_pm1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:49.472375+00:00
-- url     : https://prove2.me/theorems/96535fcb-54b8-5ac7-930b-6586dd988727
-- title:
--   Partition polytope: vertices with $t=0$ and $\langle w,z\rangle<1$ are $\pm1$ vectors
-- statement:
--   In the Partition construction of Theorem 3.3, let $w\in\mathbb Z^d$ and
--
--   $$X=\{(t,z)\in[0,1]\times\mathbb R^d:\ \|z\|_\infty\le1-t,\ \langle w,z\rangle\le1-t\}.$$
--
--   Let $s=(0,z)$ be a vertex (extreme point) of $X$ with $t=0$ and $\langle w,z\rangle<1$. Then
--
--   $$z\in\{-1,1\}^d .$$
--
--   In particular $\tilde u(s)=\langle w,z\rangle$ is an integer for such a vertex. Every other vertex is either $\bot=(1,0)$, where $\tilde u(\bot)=-1/2$, or has $\langle w,z\rangle=1$, where $\tilde u=1$. This is the half-integrality used in the proof of Lemma 3.4 ("$\tilde u$ can only take on half-integral values"). It also justifies the classification of player 1's pure strategies: a vertex with $0\le\tilde u<1$ is a $\pm1$ vector with $\langle w,z\rangle=0$, that is, a solution of the Partition instance.
--
--   **Formalization Note** Points are `Fin (d+1) → ℝ` with coordinate $0$ equal to $t$ and coordinate $i+1$ equal to $z_i$. The inner product $\langle w,z\rangle$ is `wz w s`, and extreme points are `Set.extremePoints ℝ (partX w)`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 3.4 (half-integrality of ũ on vertices) and the classification of P1's pure strategies in the proof of Theorem 3.3, pp. 8-9 (PDF pp. 10-11).

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_vertex_pm1 {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (ht : s 0 = 0) (hw : wz w s < 1) :
    ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1 := by sorry

end ProperEqExtensive.Sec3
