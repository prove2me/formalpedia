-- Prove2me | Theorems.hex_77.hex_d8.Thm_RamanujanLostNotebook_PartII_entry_1_4_1
-- name    : RamanujanLostNotebook.PartII.entry_1_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:23.145613+00:00
-- url     : https://prove2.me/theorems/77d83205-744a-46db-b848-e6564cdbc37b
-- title:
--   Mixed-base Heine transformation
-- statement:
--   Differs from the printed source: the printed statement leaves implicit that the denominators `(c q; q^2)_{n+1}` and `(-b q; q)_{2n+1}`, `(-b q; q)_∞` do not vanish; we add these as the hypotheses `hc` (`c q^{2j+1} ≠ 1` for all `j ≥ 0`) and `hb` (`b q^{j+1} ≠ -1` for all `j ≥ 0`). The quotients `-b q/a` and `c q/k` are defined because the printed bounds force `a ≠ 0`, `k ≠ 0`. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.1, printed p. 14 / PDF p. 25, equation (1.4.1); lost notebook p. 3. For `|q| < 1`, `0 < |a q| < 1` and `0 < |k| < 1`: `(a q; q)_∞ (c q; q^2)_∞ / ((-b q; q)_∞ (k q^2; q^2)_∞) · ∑_{n ≥ 0} (k q^2; q^2)_n (-b q/a; q)_n a^n q^n / ((c q; q^2)_{n+1} (q; q)_n) = ∑_{n ≥ 0} (c q/k; q^2)_n (a q; q)_{2n} k^n q^{2n} / ((q^2; q^2)_n (-b q; q)_{2n+1})`, both series converging.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the printed statement leaves implicit that the denominators `(c q; q^2)_{n+1}` and `(-b q; q)_{2n+1}`, `(-b q; q)_∞` do not vanish; we add these as the hypotheses `hc` (`c q^{2j+1} ≠ 1` for all `j ≥ 0`) and `hb` (`b q^{j+1} ≠ -1` for all `j ≥ 0`). The quotients `-b q/a` and `c q/k` are defined because the printed bounds force `a ≠ 0`, `k ≠ 0`. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.1, p. 14, eq. (1.4.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_1 (a b c k q : ℂ) (hq : ‖q‖ < 1)
    (haq0 : 0 < ‖a * q‖) (haq : ‖a * q‖ < 1) (hk0 : 0 < ‖k‖) (hk : ‖k‖ < 1)
    (hc : ∀ j : ℕ, c * q ^ (2 * j + 1) ≠ 1) (hb : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ => qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
        (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) ∧
      Summable (fun n : ℕ => qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
        (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) ∧
      qPochInf (a * q) q * qPochInf (c * q) (q ^ 2) /
          (qPochInf (-(b * q)) q * qPochInf (k * q ^ 2) (q ^ 2)) *
          (∑' n : ℕ, qPoch (k * q ^ 2) (q ^ 2) n * qPoch (-(b * q / a)) q n /
            (qPoch (c * q) (q ^ 2) (n + 1) * qPoch q q n) * a ^ n * q ^ n) =
        (∑' n : ℕ, qPoch (c * q / k) (q ^ 2) n * qPoch (a * q) q (2 * n) /
          (qPoch (q ^ 2) (q ^ 2) n * qPoch (-(b * q)) q (2 * n + 1)) * k ^ n * q ^ (2 * n)) := by sorry
end RamanujanLostNotebook.PartII
