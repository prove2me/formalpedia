-- Prove2me | Theorems.hex_9c.hex_0c.Thm_RamanujanLostNotebook_PartI_entry_6_3_1_ii
-- name    : RamanujanLostNotebook.PartI.entry_6_3_1_ii
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:39.314227+00:00
-- url     : https://prove2.me/theorems/9c0c6357-81af-4f9f-8a38-d39c7b13a831
-- title:
--   Representation ii of the g ratio
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. Let g(b;λ)=G(0,b,λ;q). The continued fraction given by uₙ=(n ↦ l·q^n), dₙ=(n ↦ if n = 0 then 1 else 1 + b·q^n) converges to g(b;λq)/g(b;λ), on the stated regularity and convergence range. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0; G 0 b l q ≠ 0; regularCF ((n ↦ l·q^n)) (n ↦ if n = 0 then 1 else 1 + b·q^n). Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Denominators `1+bqⁿ` and reciprocal orientation agree; residual ≤ 1.25e-110.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. Independent pre-compile audit: Denominators `1+bqⁿ` and reciprocal orientation agree; residual ≤ 1.25e-110.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (ii).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_3_1_ii (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF ((fun n => l * q ^ n)) (fun n => if n = 0 then 1 else 1 + b * q ^ n)) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 ((fun n => l * q ^ n)) (fun n => if n = 0 then 1 else 1 + b * q ^ n) (ch6G 0 b (l * q) q / ch6G 0 b l q) := by sorry
end RamanujanLostNotebook.PartI
