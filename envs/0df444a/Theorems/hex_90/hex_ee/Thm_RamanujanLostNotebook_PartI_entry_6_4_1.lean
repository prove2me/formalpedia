-- Prove2me | Theorems.hex_90.hex_ee.Thm_RamanujanLostNotebook_PartI_entry_6_4_1
-- name    : RamanujanLostNotebook.PartI.entry_6_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:50.880633+00:00
-- url     : https://prove2.me/theorems/90ee1d68-8dc9-4bd2-ae50-fcfa18684c29
-- title:
--   Third G-ratio representation
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. The reciprocal continued fraction with uₙ=(n ↦ l·q^n - a·b·q^(2·n)) and dₙ=(n ↦ if n = 0 then 1 + a·q else 1 + q^n·(a·q + b)) converges to G(aq,b,λq;q)/G(a,b,λ;q), under the explicitly stated regularity and tail conditions. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0; G a b l q ≠ 0; regularCF (n ↦ l·q^n - a·b·q^(2·n)) (n ↦ if n = 0 then 1 + a·q else 1 + q^n·(a·q + b)). Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Numerators, denominators, and ratio orientation agree; residual ≤ 1.37e-110.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation writes the removable numerator as ∏(a+λq^k), including the a=0 specializations the book uses, instead of applying totalized division to −λ/a. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Numerators, denominators, and ratio orientation agree; residual ≤ 1.37e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.4.1, p. 161, eq. (6.4.4).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_4_1 (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G a b l q ≠ 0) (hreg : ch6RegularCF (fun n => l * q ^ n - a * b * q ^ (2 * n)) (fun n => if n = 0 then 1 + a * q else 1 + q ^ n * (a * q + b))) :
    Summable (ch6Term a b l q) ∧
    Summable (ch6Term (a * q) b (l * q) q) ∧
    ch6HasCF true 1 (fun n => l * q ^ n - a * b * q ^ (2 * n)) (fun n => if n = 0 then 1 + a * q else 1 + q ^ n * (a * q + b)) (ch6G (a * q) b (l * q) q / ch6G a b l q) := by sorry
end RamanujanLostNotebook.PartI
