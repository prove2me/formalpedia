-- Prove2me | Theorems.hex_72.hex_67.Thm_RamanujanLostNotebook_PartII_entry_2_3_1_b
-- name    : RamanujanLostNotebook.PartII.entry_2_3_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:56.609982+00:00
-- url     : https://prove2.me/theorems/7267cb9a-01af-4725-bf8c-c262bb898751
-- title:
--   The signed specialization of the square-exponent sum
-- statement:
--   Let a,q be complex with |q|<1 and |aq|<1. Both series converge absolutely and ∑_{n≥0}(−1)^na^{2n}q^{n²}/(a²q²;q²)_n=1−a∑_{m≥1}a^mq^m/(−aq;q)_m. Differs from the printed source: we state |q|<1 and |aq|<1 for the specialized identity, transferring the printed |bq|<1 condition through a=−b and the renaming b→a. The denominator factors are then nonzero. This is our explicit specialization-domain clarification. The pre-compile audit confirmed the printed specialization and its |aq|<1 domain, with largest three-point residual 3.41e−84 (83 agreeing digits) and q=0 giving 1=1.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we state |q|<1 and |aq|<1 for the specialized identity, transferring the printed |bq|<1 condition through a=−b and the renaming b→a. The denominator factors are then nonzero. This is our explicit specialization-domain clarification. The pre-compile audit confirmed the printed specialization and its |aq|<1 domain, with largest three-point residual 3.41e−84 (83 agreeing digits) and q=0 giving 1=1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.1, p. 46, eq. (2.3.2).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_2_3_1_b (a q : ℂ) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    ∃ s : ℂ,
      HasSum (fun n : ℕ => a ^ (n + 1) * q ^ (n + 1) / qPoch (-a * q) q (n + 1)) s ∧
      HasSum (fun n : ℕ => (-1 : ℂ) ^ n * a ^ (2 * n) * q ^ (n ^ 2) /
        qPoch (a ^ 2 * q ^ 2) (q ^ 2) n) (1 - a * s) := by sorry
end RamanujanLostNotebook.PartII
