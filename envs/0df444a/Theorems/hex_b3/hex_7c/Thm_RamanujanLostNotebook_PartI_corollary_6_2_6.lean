-- Prove2me | Theorems.hex_b3.hex_7c.Thm_RamanujanLostNotebook_PartI_corollary_6_2_6
-- name    : RamanujanLostNotebook.PartI.corollary_6_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:51.201604+00:00
-- url     : https://prove2.me/theorems/b37c48fc-cb5d-426f-bb87-516532782ddd
-- title:
--   Special continued fraction 6
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. For |q|<1, with the explicit parameter regularity where applicable, the fraction with d₀=1, dₙ=1 and uₙ given by (n ↦ q^n) converges; its value, multiplied by 1, is Q∞ q (q^5)·Q∞ (q^4) (q^5) / (Q∞ (q^2) (q^5)·Q∞ (q^3) (q^5)). Exact assumptions: |q| < 1. Differs from the printed source: We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Rogers–Ramanujan product orientation agrees; residual ≤ 1.17e-110.
--
--   **Discrepancy from the printed source.** We make the chapter’s inherited |q|<1 condition explicit. Independent pre-compile audit: Rogers–Ramanujan product orientation agrees; residual ≤ 1.17e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.6, p. 153, unnumbered.

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem corollary_6_2_6 (q : ℂ) (hq : ‖q‖ < 1) :
    ch6HasCF true 1 ((fun n => q ^ n)) (fun _ => 1)
      (qPochInf q (q ^ 5) * qPochInf (q ^ 4) (q ^ 5) / (qPochInf (q ^ 2) (q ^ 5) * qPochInf (q ^ 3) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
