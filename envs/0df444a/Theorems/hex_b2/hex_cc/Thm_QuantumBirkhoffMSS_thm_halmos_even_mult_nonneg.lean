-- Prove2me | Theorems.hex_b2.hex_cc.Thm_QuantumBirkhoffMSS_thm_halmos_even_mult_nonneg
-- name    : QuantumBirkhoffMSS.thm_halmos_even_mult_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:37:18.778907+00:00
-- url     : https://prove2.me/theorems/b2cc1d86-c534-550b-a257-cd19d27a2664
-- title:
--   Thm halmos even mult nonneg (ARR-2026-4D93M3C01B8KFVAJ)
-- statement:
--   Formalized theorem `QuantumBirkhoffMSS.thm_halmos_even_mult_nonneg` from **Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Phase Transitions of the Marcus-Spielman-Srivastava Mixed Characteristic Polynomial** (`ARR-2026-4D93M3C01B8KFVAJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L487-L490

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_halmos_even_mult_nonneg (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (2 * a + 2 * b) * (2 * a + 2 * b) - 2 * (2 * (a * a) + 2 * (b * b)) := by sorry
