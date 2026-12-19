-- Prove2me | Theorems.hex_6b.hex_7e.Thm_ProperEqExtensive_Sec22_isMultilinear_squaring
-- name    : ProperEqExtensive.Sec22.isMultilinear_squaring
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:10.092924+00:00
-- url     : https://prove2.me/theorems/6b7ec761-79ac-5835-b2ac-066474ae2b2b
-- title:
--   Player-level multilinearity allows repeated squaring of constants
-- statement:
--   The player-level multilinearity condition `IsMultilinear` used in this mission does not rule out repeated squaring of constants. The source's condition, which also counts constants as leaves, does.
--
--   For every $n\in\mathbb N$ there is a well-formed arithmetic circuit $C_n$ with no inputs and $n+1$ gates,
--
--   $$
--   g_0=2,\qquad g_{i+1}=g_i\times g_i\quad(0\le i<n),
--   $$
--
--   whose only constants are $2$, such that:
--
--   1. $C_n$ satisfies `IsMultilinear blk` for **every** assignment `blk` of inputs to players: the operands of every multiplication depend on no player at all;
--   2. if $n\ge 1$, $C_n$ is **not** multilinear in the sense of the source (definition `ProperEqExtensive_MLPaper`), since $g_1=g_0\times g_0$ multiplies the same constant occurrence with itself;
--   3. the last gate computes
--
--   $$
--   v_n=2^{2^{n}}.
--   $$
--
--   With $Q=2$, the bound $|v_j|\le (2Q)^{j+1}=4^{j+1}$ of `ProperEqExtensive.Sec22.multilinear_value_bound` fails for $j=n\ge 5$. So the source's clause "disjoint sets of inputs **and rational constants**" in Section 2.2 is necessary for its remark that multilinearity prohibits repeated squaring. The mission's results only use `IsMultilinear` for hardness constructions and for affineness in each player's block, which are unaffected.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): definition of multilinear circuits ("disjoint sets of inputs and rational constants") and the repeated-squaring example 2^{2^n}.

import Mathlib
import Definitions.hex_18.hex_16.Def_ProperEqExtensive_MLPaper

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem isMultilinear_squaring (n : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.nIn = 0 ∧ C.gates.length = n + 1 ∧
      (∀ q : ℚ, Gate.const q ∈ C.gates → q = 2) ∧ (∀ blk : ℕ → ℕ, C.IsMultilinear blk) ∧
      (n ≠ 0 → ¬ C.IsMultilinearPaper) ∧
      ∀ inp : ℕ → ℝ, (C.values inp).getD n 0 = 2 ^ 2 ^ n := by sorry

end ProperEqExtensive.Sec22
