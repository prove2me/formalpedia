-- Prove2me | Theorems.hex_a2.hex_b2.Thm_CatalyticNC2_tradeoff_arith_capped
-- name    : CatalyticNC2.tradeoff_arith_capped
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:25:33.637881+00:00
-- url     : https://prove2.me/theorems/a2b21111-04bc-5508-93b3-91ea84c55fa3
-- title:
--   Arithmetic for the capped branch b = D of the catalytic tradeoff
-- statement:
--   Let $a, n, D \in \mathbb{N}$ with $n \ge 8$, $1 \le D < \lfloor\log_2 n\rfloor$, and $D \le a(\lfloor\log_2 n\rfloor)^2$. Put $b := D$ and $L := \lceil D/b\rceil = (D+b-1)/b$. Then $L = 1$ (a single slab), the hypotheses force $a \ge 1$ and hence $1 \le a\,D$ (equivalently $L \le a\,b$), and the two logarithmic quantities entering the tradeoff bounds satisfy $\log_2(D+2) \le \log_2(\lfloor\log_2 n\rfloor) + 2$ (looser than $\log_2(D+2) \le \log_2 b + 2$ because $D < \lfloor\log_2 n\rfloor$, and sufficient) and $\log_2(D+1+n) \le \lfloor\log_2 n\rfloor + 1$. This is the capped branch $b = D$ of the slab width $b := \min(D, \lfloor\log_2 n\rfloor)$; the uncapped branch $b = \lfloor\log_2 n\rfloor$ is the companion theorem `CatalyticNC2.tradeoff_arith`. Scope: parameter arithmetic only — no complexity statement, no machine or input-format construction, and no progress on `CatalyticNC2.main_tradeoff` or `CatalyticNC2.nc2_in_almost_catalytic_logspace`. The lemma is non-vacuous for every $a \ge 1$ (witness $n = 8$, $D = 1$) and vacuous at $a = 0$; $D = 0$ is excluded and is a separate edge case.
-- source:
--   Derived component — no theorem in the paper states this arithmetic; the bounds follow from the parameter choices of Theorem 1 (p. 8) and Theorem 2(2) (p. 9) of R. Williams, "NC2 is in Almost Catalytic Logspace", https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf

import Mathlib

namespace CatalyticNC2

theorem tradeoff_arith_capped (a n D : ℕ) (hn : 8 ≤ n) (hD : D ≤ a * Nat.log 2 n ^ 2)
    (hD1 : 1 ≤ D) (hDb : D < Nat.log 2 n) :
    let b := D
    let L := (D + b - 1) / b
    L = 1 ∧ Nat.log 2 (b + 2) ≤ Nat.log 2 (Nat.log 2 n) + 2 ∧
      1 ≤ a * b ∧ Nat.log 2 (b + 1 + n) ≤ Nat.log 2 n + 1 := by sorry

end CatalyticNC2
