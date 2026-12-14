-- Prove2me | Theorems.hex_57.hex_20.Thm_CatalyticNC2_tradeoff_arith
-- name    : CatalyticNC2.tradeoff_arith
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:11:57.191761+00:00
-- url     : https://prove2.me/theorems/5720ae3f-2951-57ee-9304-7a04e626e350
-- title:
--   Arithmetic for the uncapped slab width b = ⌊log₂ n⌋ in the catalytic tradeoff
-- statement:
--   For parameters $(a,n,D)$ of natural numbers with $n \ge 8$ and $D \le a(\lfloor\log_2 n\rfloor)^2$, let $b = \lfloor\log_2 n\rfloor$, $L = \lceil D/b \rceil = (D+b-1)/b$, and $\lambda = \lfloor\log_2 b\rfloor$. Then $3 \le b \le n$, $\lambda \ge 1$, $L \le a\,b$ (no additive slack), $\log_2(b+2) \le \lambda + 2$, and $\log_2(b+1+n) \le b+1$ — the last because `unary b` has length $b+1$ and `encode` has length $n$. This is the arithmetic for the *uncapped* branch $b = \lfloor\log_2 n\rfloor$: the main tradeoff additionally requires $1 \le b \le D$, so $D < b$ is a separate branch (e.g. $b := D$), and the input-format simulator and exact catalytic-tape-length matching are separate obligations. The lemma proves no complexity statement.
-- source:
--   Derived component — no theorem in the paper states this arithmetic; the bounds follow from the parameter choices of Theorem 1 (p. 8) and Theorem 2(2) (p. 9) of R. Williams, "NC2 is in Almost Catalytic Logspace", https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf

import Mathlib

namespace CatalyticNC2

theorem tradeoff_arith (a n D : ℕ) (hn : 8 ≤ n) (hD : D ≤ a * Nat.log 2 n ^ 2) :
    let b := Nat.log 2 n
    let L := (D + b - 1) / b
    let lam := Nat.log 2 b
    3 ≤ b ∧ b ≤ n ∧ 1 ≤ lam ∧ L ≤ a * b ∧
      Nat.log 2 (b + 2) ≤ lam + 2 ∧ Nat.log 2 (b + 1 + n) ≤ b + 1 := by sorry

end CatalyticNC2
