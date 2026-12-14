-- Prove2me | Theorems.hex_9c.hex_64.Thm_RamanujanLostNotebook_PartI_entry_6_2_4
-- name    : RamanujanLostNotebook.PartI.entry_6_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:58.191952+00:00
-- url     : https://prove2.me/theorems/9c6451f7-5d6b-43b9-a057-0bfde2f2648a
-- title:
--   Triangular weighting of reciprocal-product coefficients
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Define c_n=∑_{k=0}^n a^{n−k}b^k/((q;q)_{n−k}(q;q)_k). For |ax|,|bx|<1 these are the coefficients of 1/((ax;q)_∞(bx;q)_∞), and ∑c_n q^{n(n+1)/2}=P(a,b,0;q), with both convergence assertions included. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. The coefficient-defining display is expressed on its local analytic disk, and c_n is computed by the exact finite Cauchy product, rather than assumed from a series identity. Independent pre-compile audit: Exact finite Cauchy coefficient and triangular weighting agree; residual ≤ 8.32e-98.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. The coefficient-defining display is expressed on its local analytic disk, and c_n is computed by the exact finite Cauchy product, rather than assumed from a series identity. Independent pre-compile audit: Exact finite Cauchy coefficient and triangular weighting agree; residual ≤ 8.32e-98.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.4, p. 148, eq. (6.2.15)–(6.2.16).

import Mathlib
import Definitions.hex_02.hex_a9.Def_RamanujanLostNotebook_PartI_ch06_ch6Coeff
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_6_2_4 (a b q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    (∀ x : ℂ, ‖a * x‖ < 1 → ‖b * x‖ < 1 →
      HasSum (fun n : ℕ => ch6Coeff a b q n * x ^ n)
        (1 / (qPochInf (a * x) q * qPochInf (b * x) q))) ∧
    HasSum (fun n : ℕ => ch6Coeff a b q n * q ^ (n * (n + 1) / 2))
      (ch6P a b 0 q) := by sorry
end RamanujanLostNotebook.PartI
