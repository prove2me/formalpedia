-- Prove2me | Theorems.hex_5b.hex_51.Thm_MounirSy_CyclicDifferenceBases
-- name    : MounirSy.CyclicDifferenceBases
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-17T20:15:19.690481+00:00
-- url     : https://prove2.me/theorems/5b51ca0d-8247-5773-9d57-f050a7ab1c37
-- title:
--   Asymptotically optimal difference bases in cyclic groups of every order
-- statement:
--   For $N\ge 1$, let $\Delta(C_N)$ be the least cardinality of a set $A$ of residues modulo $N$ such that every residue is a difference of two elements of $A$. Then
--   $$
--   \lim_{N\to\infty}\frac{\Delta(C_N)}{\sqrt N}=1.
--   $$
--   This is Problem 4.20 of Banakh and Gavrylkiv, Difference bases in cyclic groups, arXiv:1702.02631v6, p. 10. It concerns all orders, including primes and prime powers.
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.1.0/results/011-cyclic-bases/CyclicBases.lean#L927-L936

import Mathlib

open Filter
open scoped Topology

theorem MounirSy.CyclicDifferenceBases :
    Tendsto (fun n : ℕ =>
    ((sInf {k : ℕ | ∃ A : Finset (ZMod n), A.card = k ∧
      ∀ x : ZMod n, ∃ a ∈ A, ∃ b ∈ A, x = a - b} : ℕ) : ℝ) /
      Real.sqrt n) atTop (𝓝 1) := by sorry
