-- Prove2me | Theorems.hex_74.hex_80.Thm_RamanujanLostNotebook_PartII_entry_1_4_18
-- name    : RamanujanLostNotebook.PartII.entry_1_4_18
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:48:38.359635+00:00
-- url     : https://prove2.me/theorems/748098f5-c5f6-4e7d-8aa0-8300baed757c
-- title:
--   Editorially completed mixed-base transformation
-- statement:
--   Differs from the printed source: (1) the book says "any complex a and b with b ≠ 0", but the right series has terms asymptotic to a nonzero constant times `(-a/b)^n`, so it diverges when `‖a‖ ≥ ‖b‖` (e.g. `q = 1/2`, `a = -2`, `b = 1`, where all denominators are nonzero and the terms exceed `e^{-2/3} 2^n`); we restrict to `‖a‖ < ‖b‖` (hypothesis `hab`), the condition `|t| < 1` for `t = -a/b` used by the book's proof via (1.2.1). (2) the printed statement leaves implicit the nonvanishing of the denominators `(a q; q)_∞`, `(a q^2; q^2)_n`, `(a q^2; q^2)_∞` and `(-b q; q)_{2n}`; we add hypotheses `ha` (`a q^{j+1} ≠ 1` for every `j ≥ 0`) and `hb'` (`b q^{j+1} ≠ -1` for every `j ≥ 0`). The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed. All analytic parameters are complex. Entry 1.4.18 ((1.4.24), printed p. 22, lost notebook p. 27), in the corrected form given by Andrews and Berndt (the notebook's own claim is crossed out and its right side unfinished, so only the editors' completed identity is stated). For `‖q‖ < 1`, `b ≠ 0`, `∑_{n ≥ 0} (-a/b; q^2)_n b^n q^{n(n+1)/2} / ((q; q)_n (a q^2; q^2)_n) = (-b q; q)_∞ / (a q; q)_∞ · { (-a/b; q^2)_∞ (a q; q)_∞ / (a q^2; q^2)_∞ · ∑_{n ≥ 0} (-b q^2; q^2)_n / ((q^2; q^2)_n (-b q; q)_{2n}) (-a/b)^n }`, with the printed unsimplified factors `(a q; q)_∞` kept. Both series are asserted summable.
--
--   **Discrepancy from the printed source.** Differs from the printed source: (1) the book says "any complex a and b with b ≠ 0", but the right series has terms asymptotic to a nonzero constant times `(-a/b)^n`, so it diverges when `‖a‖ ≥ ‖b‖` (e.g. `q = 1/2`, `a = -2`, `b = 1`, where all denominators are nonzero and the terms exceed `e^{-2/3} 2^n`); we restrict to `‖a‖ < ‖b‖` (hypothesis `hab`), the condition `|t| < 1` for `t = -a/b` used by the book's proof via (1.2.1). (2) the printed statement leaves implicit the nonvanishing of the denominators `(a q; q)_∞`, `(a q^2; q^2)_n`, `(a q^2; q^2)_∞` and `(-b q; q)_{2n}`; we add hypotheses `ha` (`a q^{j+1} ≠ 1` for every `j ≥ 0`) and `hb'` (`b q^{j+1} ≠ -1` for every `j ≥ 0`). The formula correction is Andrews–Berndt’s; our exclusions or equivalent indexing are separate. The original manuscript version is not asserted. Domain and representation adjustments above are ours; no Lean proof is claimed.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.4.18, p. 22, eq. (1.4.24).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_1_4_18 (a b q : ℂ) (hq : ‖q‖ < 1) (hb : b ≠ 0) (hab : ‖a‖ < ‖b‖)
    (ha : ∀ j : ℕ, a * q ^ (j + 1) ≠ 1) (hb' : ∀ j : ℕ, b * q ^ (j + 1) ≠ -1) :
    Summable (fun n : ℕ =>
      qPoch (-a / b) (q ^ 2) n * b ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) ∧
    Summable (fun n : ℕ =>
      qPoch (-b * q ^ 2) (q ^ 2) n / (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) *
        (-a / b) ^ n) ∧
    (∑' n : ℕ, qPoch (-a / b) (q ^ 2) n * b ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (a * q ^ 2) (q ^ 2) n)) =
      qPochInf (-b * q) q / qPochInf (a * q) q *
        (qPochInf (-a / b) (q ^ 2) * qPochInf (a * q) q / qPochInf (a * q ^ 2) (q ^ 2) *
          (∑' n : ℕ, qPoch (-b * q ^ 2) (q ^ 2) n /
            (qPoch (q ^ 2) (q ^ 2) n * qPoch (-b * q) q (2 * n)) * (-a / b) ^ n)) := by sorry
end RamanujanLostNotebook.PartII
