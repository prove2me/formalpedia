-- Prove2me | Theorems.hex_74.hex_08.Thm_RobustQAC0_theorem_16
-- name    : RobustQAC0.theorem_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:48.655327+00:00
-- url     : https://prove2.me/theorems/74083366-d943-57cf-88f1-815b133b80ae
-- title:
--   Theorem 16 — binary random selector in QAC0: output $\mathrm{bin}(i)$ on $L=\lceil\log_2(n+1)\rceil$ qubits for $i$ uniform on $S(x)$ with probability $\ge1-\delta$, else $0^L$
-- statement:
--   Let $L=\lceil\log_2(n+1)\rceil$. For every $c$ there are $D,e$ such that for every $n\ge1$ and every $\delta\in(0,\tfrac12)$ with $\log_2(1/\delta)\le c(1+\log_2n)^c$ there is a QAC circuit with $n$ input qubits, $a$ ancillas and an $L$-qubit output register $Y$, of depth at most $D$ and size at most $e(n+1)^e$, such that for every $x\in\{0,1\}^n$, with $P_x(y)$ the probability that measuring $Y$ gives $y$:
--   1. if $x=0^n$, then $P_x(0^L)=1$;
--   2. if $x\ne0^n$, then measuring $Y$ gives either $0^L$ or $\mathrm{bin}(i)$ with $i\in S(x)$, where $i$ is uniformly random in $S(x)$; and with probability $\sum_{i\in S(x)}P_x(\mathrm{bin}(i))\ge1-\delta$ the latter case happens.
--
--   Here $\mathrm{bin}(i)$ is the length-$L$ binary encoding (most significant bit first) of $i\in[n]=\{1,\dots,n\}$, so $\mathrm{bin}(i)\ne0^L$.
--
--   Differences from the source:
--   - reading: "$\log(1/\delta)=\mathrm{polylog}(n)$" → for every $c$ there are $D,e$ (depending on $c$ only) that work for all $n\ge1$ and all $\delta$ with $\log_2(1/\delta)\le c(1+\log_2n)^c$; reason: every polylogarithmic bound is below $c(1+\log_2n)^c$ for some $c$; the base of the logarithm is absorbed by $c$; constant depth and polynomial size are uniform in $n$ and $\delta$
--   - reading: "$i$ is uniformly random in $S(x)$" → $P_x(\mathrm{bin}(i))=P_x(\mathrm{bin}(j))$ for all $i,j\in S(x)$, and every outcome other than $0^L$ and the $\mathrm{bin}(i)$, $i\in S(x)$, has probability $0$; reason: the distribution of $Y$ restricted to the encoded indices is uniform on $S(x)$
--   - reading: "with probability at least $1-\delta$, the latter case happens" → $\sum_{i\in S(x)}P_x(\mathrm{bin}(i))\ge1-\delta$; reason: the latter case is the outcome $\mathrm{bin}(i)$ with $i\in S(x)$
--   - encoding: a circuit with input $x$, ancillas and output register $Y$ → a QAC circuit on $n+a+\ell$ wires run on $|x\rangle|0^a\rangle|0^\ell\rangle$; depth $\le D$, size $\le e(n+1)^e$; reason: register layout; "constant-depth, polynomial-size" with explicit constants
--   - reading: $\mathrm{bin}(i)$, "the length-$L$ binary encoding of $i\in[n]$" (bit order not fixed) → most significant bit first, of the number $i\in\{1,\dots,n\}$ (`natToBits L (i+1)` for the 0-based Lean index); reason: the paper fixes no bit order; any fixed order gives an equivalent statement by relabelling the output wires
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Theorem 16, p. 23

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns

namespace RobustQAC0

open QAlgorithms

/-- **Theorem 16** (binary random selector), arXiv:2610.02154v1, pp. 23-24. With
`L = ⌈log₂(n + 1)⌉` and "`log(1/δ) = polylog(n)`" read with a free exponent: for every `c` there
are `D, e` (depending on `c` only) such that for every `n ≥ 1` and every `δ ∈ (0, 1/2)` with
`log₂(1/δ) ≤ c (1 + log₂ n)^c` there is a QAC circuit on `n + a + L` qubits (input `x`, `a`
ancillas, `L`-qubit output register `Y`) of depth `≤ D` and size `≤ e (n + 1)^e` such that, with
`P_x(y)` the probability that `Y` measures to `y`:
1. if `x = 0^n`, then `P_x(0^L) = 1`;
2. if `x ≠ 0^n`, then `Y` gives either `0^L` or `bin(i)` with `i ∈ S(x)`, `i` uniformly random in
   `S(x)`, and `Σ_{i∈S(x)} P_x(bin(i)) ≥ 1 − δ`. -/
theorem theorem_16 :
    ∀ c : ℕ, ∃ D e : ℕ, ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      Real.logb 2 (1 / δ) ≤ c * (1 + Real.logb 2 n) ^ c →
      ∃ (a : ℕ) (C : LCircuit qacGates (n + a + selLength n)),
        C.depth ≤ D ∧ C.size ≤ e * (n + 1) ^ e ∧
        ∀ x : Qubits n,
          (x = (fun _ => false) → outProb a (selLength n) C.unitary x (fun _ => false) = 1) ∧
          (x ≠ (fun _ => false) →
            (∀ y : Qubits (selLength n), outProb a (selLength n) C.unitary x y ≠ 0 →
              y = (fun _ => false) ∨ ∃ i ∈ support x, y = binIdx i) ∧
            (∀ i ∈ support x, ∀ j ∈ support x,
              outProb a (selLength n) C.unitary x (binIdx i) =
                outProb a (selLength n) C.unitary x (binIdx j)) ∧
            1 - δ ≤ ∑ i ∈ support x, outProb a (selLength n) C.unitary x (binIdx i)) := by sorry

end RobustQAC0
