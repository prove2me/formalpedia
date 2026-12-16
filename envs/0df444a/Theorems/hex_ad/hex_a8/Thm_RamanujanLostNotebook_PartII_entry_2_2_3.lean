-- Prove2me | Theorems.hex_ad.hex_a8.Thm_RamanujanLostNotebook_PartII_entry_2_2_3
-- name    : RamanujanLostNotebook.PartII.entry_2_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:30:33.852244+00:00
-- url     : https://prove2.me/theorems/ada85c39-dde8-4095-b7fa-fce31b018dca
-- title:
--   A transformation retaining a common infinite-product factor
-- statement:
--   Let a,b,c,q be complex with |q|<1 and put P_n(x,y;r)=∏_{k=0}^{n−1}(x−yr^k). The product (aq;q)_∞ and all tails (−bq^{n+1};q)_∞ and (−cq^{n+1};q)_∞ converge. The series S=∑_{n≥0}(−cq^{n+1};q)_∞ P_n(b,−aq;q)q^{n(n+1)/2}/(q;q)_n and T=∑_{n≥0}(−bq^{n+1};q)_∞(−cq^{n+1};q)_∞ P_n(a,bc;q)q^{n²+n}/(q;q)_n converge absolutely, and (aq;q)_∞ S=(aq;q)_∞ T. Differs from the printed source: on printed p.46/PDF 56 we make |q|<1 and convergence explicit, replace the scaled upper-parameter quotients by their finite polynomials P_n(b,−aq;q) and P_n(a,bc;q), and clear the lower finite denominators using shifted infinite-product tails. This is our continuation interpretation for arbitrary complex a,b,c, including a=0, b=0 and both lower-product pole families; it agrees with the display after multiplication by (−bq;q)_∞(−cq;q)_∞ on the literal regular locus. The common (aq;q)_∞ factor is retained even when zero. The pre-compile audit confirmed the homogeneous numerators and reported nonzero pole values 0.137722719605095179106066... at q=1/2, (a,b,c)=(0.7,−2,0.4) and 0.112678691775733869833623... at q=1/2, (a,b,c)=(0.7,0.3,−2), with at least 90 agreeing digits. Numerical evidence, not a proof, supports the continuation.
--
--   **Discrepancy from the printed source.** Differs from the printed source: on printed p.46/PDF 56 we make |q|<1 and convergence explicit, replace the scaled upper-parameter quotients by their finite polynomials P_n(b,−aq;q) and P_n(a,bc;q), and clear the lower finite denominators using shifted infinite-product tails. This is our continuation interpretation for arbitrary complex a,b,c, including a=0, b=0 and both lower-product pole families; it agrees with the display after multiplication by (−bq;q)_∞(−cq;q)_∞ on the literal regular locus. The common (aq;q)_∞ factor is retained even when zero. The pre-compile audit confirmed the homogeneous numerators and reported nonzero pole values 0.137722719605095179106066... at q=1/2, (a,b,c)=(0.7,−2,0.4) and 0.112678691775733869833623... at q=1/2, (a,b,c)=(0.7,0.3,−2), with at least 90 agreeing digits. Numerical evidence, not a proof, supports the continuation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.3, p. 46.

import Mathlib
import Definitions.hex_2d.hex_f3.Def_RamanujanLostNotebook_PartII_ch02_ch02ScaledPoch
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_2_2_3 (a b c q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ => 1 - (a * q) * q ^ k) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-b * q) * q ^ n) * q ^ k)) ∧
    (∀ n : ℕ, Multipliable (fun k : ℕ =>
      1 - ((-c * q) * q ^ n) * q ^ k)) ∧
    ∃ s t : ℂ,
      HasSum (fun n : ℕ =>
        qPochInf ((-c * q) * q ^ n) q *
          ch02ScaledPoch b (-a * q) q n *
          q ^ (n * (n + 1) / 2) / qPoch q q n) s ∧
      HasSum (fun n : ℕ =>
        qPochInf ((-b * q) * q ^ n) q *
          qPochInf ((-c * q) * q ^ n) q *
          ch02ScaledPoch a (b * c) q n *
          q ^ (n ^ 2 + n) / qPoch q q n) t ∧
      qPochInf (a * q) q * s = qPochInf (a * q) q * t := by sorry
end RamanujanLostNotebook.PartII
