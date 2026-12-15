-- Prove2me | Theorems.hex_d3.hex_b7.Thm_RamanujanLostNotebook_PartII_entry_2_2_4
-- name    : RamanujanLostNotebook.PartII.entry_2_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:33.837343+00:00
-- url     : https://prove2.me/theorems/d3b73970-cf84-40fe-b328-2960d4576317
-- title:
--   A limiting transformation with cubic quadratic exponent
-- statement:
--   Let a,b,q be arbitrary complex parameters with |q|<1. Every tail (−aq^{n+1};q)_∞ and (−bq^{n+1};q)_∞ converges. The two absolutely convergent series ∑_{n≥0}(−bq^{n+1};q)_∞ a^nq^{n(n+1)/2}/(q;q)_n and ∑_{n≥0}(−aq^{n+1};q)_∞(−bq^{n+1};q)_∞(−1)^n(ab)^nq^{n(3n+1)/2}/(q;q)_n have a common sum. Differs from the printed source: on printed p.46/PDF 56 we make |q|<1 and convergence explicit and replace the finite lower-parameter quotients by shifted product tails, retaining arbitrary complex a,b without pole exclusions. This is our product-cleared continuation; on the regular locus it is the displayed identity multiplied by (−bq;q)_∞, with the outside (−aq;q)_∞ absorbed into its matching tails. The pre-compile audit confirmed the original regular-locus formula and reported nonzero continued values 0.104976711166914559049921... at q=1/2, (a,b)=(−2,0.3) and 0.309754625253010465412813... at q=1/2, (a,b)=(0.7,−2), with at least 90 agreeing digits. Numerical evidence, not a proof, supports the continuation.
--
--   **Discrepancy from the printed source.** Differs from the printed source: on printed p.46/PDF 56 we make |q|<1 and convergence explicit and replace the finite lower-parameter quotients by shifted product tails, retaining arbitrary complex a,b without pole exclusions. This is our product-cleared continuation; on the regular locus it is the displayed identity multiplied by (−bq;q)_∞, with the outside (−aq;q)_∞ absorbed into its matching tails. The pre-compile audit confirmed the original regular-locus formula and reported nonzero continued values 0.104976711166914559049921... at q=1/2, (a,b)=(−2,0.3) and 0.309754625253010465412813... at q=1/2, (a,b)=(0.7,−2), with at least 90 agreeing digits. Numerical evidence, not a proof, supports the continuation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.4, p. 46.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_2_2_4 (a b q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-a * q) * q ^ n) * q ^ k)) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-b * q) * q ^ n) * q ^ k)) ∧
    ∃ s : ℂ,
      HasSum (fun n : ℕ =>
        qPochInf ((-b * q) * q ^ n) q *
          a ^ n * q ^ (n * (n + 1) / 2) / qPoch q q n) s ∧
      HasSum (fun n : ℕ =>
        qPochInf ((-a * q) * q ^ n) q *
          qPochInf ((-b * q) * q ^ n) q *
          (-1 : ℂ) ^ n * (a * b) ^ n *
          q ^ (n * (3 * n + 1) / 2) / qPoch q q n) s := by sorry
end RamanujanLostNotebook.PartII
