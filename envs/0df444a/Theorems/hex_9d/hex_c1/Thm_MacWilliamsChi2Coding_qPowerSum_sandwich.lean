-- Prove2me | Theorems.hex_9d.hex_c1.Thm_MacWilliamsChi2Coding_qPowerSum_sandwich
-- name    : MacWilliamsChi2Coding.qPowerSum_sandwich
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:33:29.292045+00:00
-- url     : https://prove2.me/theorems/9dc1ecc8-830d-5466-9b66-7726379797bb
-- title:
--   Q Power Sum sandwich: Theorem 5.1(a)/(b) (Universal Monotone Power-Sum Bracket for q-SC Primal and Dual):
-- statement:
--   Theorem 5.1(a)/(b) (Universal Monotone Power-Sum Bracket for q-SC Primal and Dual):
--       For EVERY finite tail distribution ws with all weights w in [wlo, whi] and every x in [0, 1],
--       (sum c) * x^whi <= sum c * x^w <= (sum c) * x^wlo.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MacWilliamsChi2Coding.qPowerSum_sandwich` from `lean/MacWilliamsChi2CodingCore.lean` (`ARR-2026-1KNKW23FZ89Y783W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Priori Variance-Sharpened Plotkin Bounds, Discrete-Convexity Dual-Pair Floors, Complete KL--chi^2 Equality Classification, and Nonnegative Primal--Dual q-SC S", AIRR.SCIENCE record ARR-2026-1KNKW23FZ89Y783W, https://airr.science/papers/ARR-2026-1KNKW23FZ89Y783W/ — lean/MacWilliamsChi2CodingCore.lean#L1166-L1192

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem MacWilliamsChi2Coding.qPowerSum_sandwich (x : Q) (wlo whi : Nat) (ws : List (Nat × Nat))
    (hx0 : Q.le (Q.ofNat 0) x) (hx1 : Q.le x (Q.ofNat 1))
    (hsupp : ∀ p ∈ ws, wlo ≤ p.1 ∧ p.1 ≤ whi) :
    Q.le (Q.mul (Q.ofNat (wCountNat ws)) (Q.pow x whi)) (qPowerSum x ws) ∧
    Q.le (qPowerSum x ws) (Q.mul (Q.ofNat (wCountNat ws)) (Q.pow x wlo)) := by sorry
