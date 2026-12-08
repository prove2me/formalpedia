-- Prove2me | Theorems.hex_b5.hex_3d.Thm_RobustQAC0_theorem_17
-- name    : RobustQAC0.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:22:21.33763+00:00
-- url     : https://prove2.me/theorems/b53dec1b-4161-58a4-a4ff-28a65fca5f9a
-- title:
--   Theorem 17 — approximate counter in QAC0: $w\in\{0,\dots,n\}$, $w=0$ on $|x|=0$, $(1-\varepsilon)|x|\le w\le(1+\varepsilon)|x|$ with probability $\ge1-\delta$
-- statement:
--   For every $c$ there are $D,e$ such that for every $n\ge1$ and all $\varepsilon,\delta\in(0,\tfrac12)$ with $1/\varepsilon\le c(1+\log_2n)^c$ and $\log_2(1/\delta)\le c(1+\log_2n)^c$ there is a QAC circuit with $n$ input qubits, $a$ ancillas and an output register $W$ of $L=\lceil\log_2(n+1)\rceil$ qubits, of depth at most $D$ and size at most $e(n+1)^e$, whose measured output $W$ is read as a binary integer $w$ (most significant bit first), such that for every input $x\in\{0,1\}^n$:
--   0. $w\in\{0,\dots,n\}$ with probability $1$;
--   1. if $|x|=0$, then $w=0$ with probability $1$;
--   2. if $|x|>0$, then $(1-\varepsilon)|x|\le w\le(1+\varepsilon)|x|$ with probability at least $1-\delta$.
--
--   Differences from the source:
--   - reading: "$1/\varepsilon=\mathrm{polylog}(n)$ and $\log(1/\delta)=\mathrm{polylog}(n)$" → for every $c$ there are $D,e$ (depending on $c$ only) that work for all $n\ge1$ and all $\varepsilon,\delta$ with $1/\varepsilon\le c(1+\log_2n)^c$ and $\log_2(1/\delta)\le c(1+\log_2n)^c$; reason: every polylogarithmic bound is below $c(1+\log_2n)^c$ for some $c$; constant depth and polynomial size are uniform in $n,\varepsilon,\delta$
--   - reading: "outputs an integer $w\in\{0,\dots,n\}$" (encoding not fixed) → the output register has $L=\lceil\log_2(n+1)\rceil$ qubits read as a binary integer, most significant bit first, and $P(w\le n)=1$; reason: the paper does not fix the output encoding; $L$ bits are exactly enough for $\{0,\dots,n\}$, and the range clause is kept as a separate conjunct
--   - encoding: a circuit that "on input $x$ outputs" $w$ → a QAC circuit on $n+a+L$ wires run on $|x\rangle|0^a\rangle|0^L\rangle$; depth $\le D$, size $\le e(n+1)^e$; reason: register layout; "constant-depth, polynomial-size" with explicit constants
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Theorem 17, p. 24

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns

namespace RobustQAC0

open QAlgorithms

/-- **Theorem 17** (approximate counter), arXiv:2610.02154v1, p. 24. "`1/ε = polylog(n)`" and
"`log(1/δ) = polylog(n)`" are read with a free exponent: for every `c` there are `D, e`
(depending on `c` only) such that for every `n ≥ 1` and all `ε, δ ∈ (0, 1/2)` with
`1/ε ≤ c (1 + log₂ n)^c` and `log₂(1/δ) ≤ c (1 + log₂ n)^c` there is a QAC circuit on
`n + a + L` qubits, `L = ⌈log₂(n + 1)⌉`, of depth `≤ D` and size `≤ e (n + 1)^e`, whose output
register `W` is read as the binary integer `w` (most significant bit first), such that for every
input `x ∈ {0,1}^n`:
0. `w ∈ {0, …, n}` with probability `1`;
1. if `|x| = 0`, then `w = 0` with probability `1`;
2. if `|x| > 0`, then `(1 − ε)|x| ≤ w ≤ (1 + ε)|x|` with probability at least `1 − δ`. -/
theorem theorem_17 :
    ∀ c : ℕ, ∃ D e : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ ε δ : ℝ, 0 < ε → ε < 1 / 2 → 0 < δ → δ < 1 / 2 →
      1 / ε ≤ c * (1 + Real.logb 2 n) ^ c →
      Real.logb 2 (1 / δ) ≤ c * (1 + Real.logb 2 n) ^ c →
      ∃ (a : ℕ) (C : LCircuit qacGates (n + a + selLength n)),
        C.depth ≤ D ∧ C.size ≤ e * (n + 1) ^ e ∧
        ∀ x : Qubits n,
          outProbE a (selLength n) C.unitary x (fun y => bitsToNat y ≤ n) = 1 ∧
          (hammingWeight x = 0 →
            outProbE a (selLength n) C.unitary x (fun y => bitsToNat y = 0) = 1) ∧
          (0 < hammingWeight x →
            1 - δ ≤ outProbE a (selLength n) C.unitary x (fun y =>
              (1 - ε) * (hammingWeight x : ℝ) ≤ (bitsToNat y : ℝ) ∧
                (bitsToNat y : ℝ) ≤ (1 + ε) * (hammingWeight x : ℝ))) := by sorry

end RobustQAC0
