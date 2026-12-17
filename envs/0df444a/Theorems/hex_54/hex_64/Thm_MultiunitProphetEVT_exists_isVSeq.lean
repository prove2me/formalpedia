-- Prove2me | Theorems.hex_54.hex_64.Thm_MultiunitProphetEVT_exists_isVSeq
-- name    : MultiunitProphetEVT.exists_isVSeq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:41:42.876483+00:00
-- url     : https://prove2.me/theorems/54647587-6a76-502b-9c79-874e212e50a7
-- title:
--   Existence of the sequence $\{v_k\}$ of Theorem 3.1
-- statement:
--   Fix $\gamma\in(0,1)$. There is a sequence $\{v_k\}_{k\ge1}$ with $v_1=1$ such that, for every $k\ge2$, the increment $v_k-v_{k-1}$ is positive and is the unique positive solution $x$ of
--
--   $$x^{1/\gamma}+v_{k-1}\,x^{1/\gamma-1}-1=0 .$$
--
--   This is the existence and uniqueness of roots asserted in the statement of Theorem 3.1. For $a\ge0$ the map $x\mapsto x^{1/\gamma-1}(x+a)$ increases strictly from $0$ to $\infty$ on $[0,\infty)$, so the equation with $a=v_{k-1}$ has exactly one positive root. The sequence $\{v_k\}$ gives the leading constant $v_k/(1-\gamma)^\gamma$ of the optimal online value $V^{dp}(n,k)$ in units of $U(n)$ (Proposition 6.3).
--
--   **Formalization Note.** The predicate `IsVSeq γ v` encodes $v_1=1$ and the root property for $k\ge2$; $v_0$ is unconstrained.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Theorem 3.1, p. 6 (PDF 6): 'v_k − v_{k−1} is the unique positive value of x solving x^{1/γ} + v_{k−1} x^{1/γ−1} − 1 = 0'.

import Mathlib
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

namespace MultiunitProphetEVT

open Set

theorem exists_isVSeq (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) : ∃ v : ℕ → ℝ, IsVSeq γ v := by sorry

end MultiunitProphetEVT
