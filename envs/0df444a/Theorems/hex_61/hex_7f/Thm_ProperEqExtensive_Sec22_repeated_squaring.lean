-- Prove2me | Theorems.hex_61.hex_7f.Thm_ProperEqExtensive_Sec22_repeated_squaring
-- name    : ProperEqExtensive.Sec22.repeated_squaring
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:09:12.303808+00:00
-- url     : https://prove2.me/theorems/617f5c33-3f40-54c2-a93d-a92605ecd356
-- title:
--   Repeated squaring computes $2^{2^n}$ with $n+1$ gates
-- statement:
--   Repeated squaring: an arithmetic circuit with $n+1$ gates computes $2^{2^n}$.
--
--   For every $n\ge0$, consider the arithmetic circuit $C_n$ with no inputs and gates $g_0,\dots,g_n$, where
--
--   $$
--   g_0 = 2,\qquad g_i = g_{i-1}\times g_{i-1}\quad(1\le i\le n),
--   $$
--
--   and the single output $g_n$. Then:
--   1. $C_n$ is a well-formed circuit with $0$ inputs and $1$ output;
--   2. $C_n$ has exactly $n+1$ gates;
--   3. $C_n$ outputs the number $2^{2^n}$.
--
--   This is the example in Section 2.2 of the source showing that "a generic arithmetic circuit may not be efficiently computable": a circuit of linear size can output a number with $2^n+1$ binary digits. It motivates the restriction to piecewise linear or multilinear circuits in the definitions of PPAD and of polytope games.
--
--   **Formalization Note** The circuit is the structure `Circuit` of the platform definition `ProperEqExtensive_Circuit`, with gate list $[\,\mathrm{const}\ 2,\ \mathrm{mul}\ 0\ 0,\ \dots,\ \mathrm{mul}\ (n-1)\ (n-1)\,]$ and output list $[n]$. The source counts the $n$ multiplication gates; the constant gate $2$ makes $n+1$ gates in total.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2, p. 6 (PDF p. 8): 'one can write down an arithmetic circuit that computes the number 2^{2^n} by repeated squaring in n gates.'

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Sec22

open ProperEqExtensive

theorem repeated_squaring (n : ℕ) :
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).HasShape 0 1 ∧
    (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).gates.length = n + 1 ∧
    ∀ x : Fin 0 → ℝ, (Circuit.mk 0 ((List.range (n + 1)).map fun i =>
        if i = 0 then Gate.const 2 else Gate.mul (i - 1) (i - 1)) [n]).toFun 1 x 0 = 2 ^ 2 ^ n := by
  sorry

end ProperEqExtensive.Sec22
