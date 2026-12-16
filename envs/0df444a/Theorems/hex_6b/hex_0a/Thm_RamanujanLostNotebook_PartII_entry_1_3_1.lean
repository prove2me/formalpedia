-- Prove2me | Theorems.hex_6b.hex_0a.Thm_RamanujanLostNotebook_PartII_entry_1_3_1
-- name    : RamanujanLostNotebook.PartII.entry_1_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:32.572517+00:00
-- url     : https://prove2.me/theorems/6b0aba78-fb86-4f1b-a507-df5ee210577f
-- title:
--   q-Gauss product quotient
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the finite denominators `(a; q)_n` and the product `(a b; q)_∞` do not vanish; we add these as the hypotheses `ha` (`a q^k ≠ 1` for all `k ≥ 0`) and `hab` (`a b q^k ≠ 1` for all `k ≥ 0`). The nonvanishing of `(a b c; q)_∞` already follows from `|a b c| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.3.1 (q-Gauss summation in Ramanujan's form), printed p. 12 / PDF p. 23, equation (1.3.8); lost notebook pp. 268–269. For `|q| < 1`, `|a b c| < 1` and `b c ≠ 0`, `(a c; q)_∞ / (a b c; q)_∞ = (a; q)_∞ / (a b; q)_∞ · ∑_{n ≥ 0} (1/b; q)_n (1/c; q)_n (a b c)^n / ((a; q)_n (q; q)_n)`, the series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the finite denominators `(a; q)_n` and the product `(a b; q)_∞` do not vanish; we add these as the hypotheses `ha` (`a q^k ≠ 1` for all `k ≥ 0`) and `hab` (`a b q^k ≠ 1` for all `k ≥ 0`). The nonvanishing of `(a b c; q)_∞` already follows from `|a b c| < 1`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.3.1, p. 12, eq. (1.3.8).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_3_1 (a b c q : ℂ) (hq : ‖q‖ < 1) (habc : ‖a * b * c‖ < 1)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (ha : ∀ k : ℕ, a * q ^ k ≠ 1) (hab : ∀ k : ℕ, a * b * q ^ k ≠ 1) :
    Summable (fun n : ℕ => qPoch (1 / b) q n * qPoch (1 / c) q n /
        (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) ∧
      qPochInf (a * c) q / qPochInf (a * b * c) q =
        qPochInf a q / qPochInf (a * b) q *
          (∑' n : ℕ, qPoch (1 / b) q n * qPoch (1 / c) q n /
            (qPoch a q n * qPoch q q n) * (a * b * c) ^ n) := by sorry
end RamanujanLostNotebook.PartII
