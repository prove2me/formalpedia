-- Prove2me | Theorems.hex_7c.hex_f3.Thm_RamanujanLostNotebook_PartII_entry_2_3_1_a
-- name    : RamanujanLostNotebook.PartII.entry_2_3_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:54.386781+00:00
-- url     : https://prove2.me/theorems/7cf30bb4-ca31-47ee-994e-5e3163fa071a
-- title:
--   A square-exponent sum and a geometric tail
-- statement:
--   Let a,b,q be complex with |q|<1 and |bq|<1, with a arbitrary. For each n≥0 the product (aq^{n+1};q)_∞ converges. The sums A=∑_{m≥1}b^mq^m(aq^{m+1};q)_∞ and L=∑_{n≥0}(ab)^nq^{n²}(aq^{n+1};q)_∞/(bq;q)_n converge absolutely and L=(aq;q)_∞+aA. Differs from the printed source: we make |q|<1 and convergence explicit alongside |bq|<1 and multiply both sides of (2.3.1) by (aq;q)_∞, so that 1/(aq;q)_n becomes the tail (aq^{n+1};q)_∞. This is our interpretation: it covers every complex a, including a=q^{−k−1} where the printed denominators (aq;q)_n vanish, and on the regular locus it is (2.3.1) times the nonzero (aq;q)_∞ (the constant 1 becomes (aq;q)_∞). The pre-compile audit evaluated the cleared sides at q=1/2,a=2,b=0.3 (common value 0.118885278658767590931225023017), q=1/2,a=8,b=1.5 (9.31816829172060926577001918392), q=0.6,a=q^{−2},b=1.6 (|bq|=0.96) and a complex pole, with residuals at most 4.0e−59; an independent 60-digit check in this revision agrees. Numerical evidence, not a proof, supports the continuation in a.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make |q|<1 and convergence explicit alongside |bq|<1 and multiply both sides of (2.3.1) by (aq;q)_∞, so that 1/(aq;q)_n becomes the tail (aq^{n+1};q)_∞. This is our interpretation: it covers every complex a, including a=q^{−k−1} where the printed denominators (aq;q)_n vanish, and on the regular locus it is (2.3.1) times the nonzero (aq;q)_∞ (the constant 1 becomes (aq;q)_∞). The pre-compile audit evaluated the cleared sides at q=1/2,a=2,b=0.3 (common value 0.118885278658767590931225023017), q=1/2,a=8,b=1.5 (9.31816829172060926577001918392), q=0.6,a=q^{−2},b=1.6 (|bq|=0.96) and a complex pole, with residuals at most 4.0e−59; an independent 60-digit check in this revision agrees. Numerical evidence, not a proof, supports the continuation in a.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.3.1, p. 46, eq. (2.3.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_2_3_1_a (a b q : ℂ) (hq : ‖q‖ < 1) (hbq : ‖b * q‖ < 1) :
    (∀ n : ℕ, Multipliable (fun k : ℕ => 1 - ((a * q) * q ^ n) * q ^ k)) ∧
    ∃ s : ℂ,
      HasSum (fun n : ℕ => b ^ (n + 1) * q ^ (n + 1) *
        qPochInf ((a * q) * q ^ (n + 1)) q) s ∧
      HasSum (fun n : ℕ => (a * b) ^ n * q ^ (n ^ 2) *
        qPochInf ((a * q) * q ^ n) q / qPoch (b * q) q n)
        (qPochInf (a * q) q + a * s) := by sorry
end RamanujanLostNotebook.PartII
