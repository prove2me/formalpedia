-- Prove2me | Theorems.hex_ba.hex_5c.Thm_RamanujanLostNotebook_PartI_entry_6_3_1_iii
-- name    : RamanujanLostNotebook.PartI.entry_6_3_1_iii
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:59.39223+00:00
-- url     : https://prove2.me/theorems/ba5c763d-5015-4a29-8aa4-456e0e58acba
-- title:
--   Representation iii of the g ratio
-- statement:
--   Let (t;q)_n=∏_{k=0}^{n−1}(1−tq^k) and (t;q)_∞=∏_{k≥0}(1−tq^k). Let G(a,b,λ;q)=∑_{n≥0}∏_{k=0}^{n−1}(a+λq^k)q^{n(n+1)/2}/((q;q)_n(−bq;q)_n), and P(a,b,λ;q)=(−bq;q)_∞G(a,b,λ;q). Write U(a,b,λ;q)_n=aq^((n+1)/2)+λq^n for odd n≥1 and bq^(n/2)+λq^n for even n≥1. For numerators u_n and denominators d_n, A_{−1}=1, A_0=d_0, B_{−1}=0, B_0=1 and X_n=d_n X_{n−1}+u_n X_{n−2} for X=A,B. The ordinary fraction is lim A_n/B_n; its reciprocal is lim B_n/A_n. Early poles are permitted but the actual denominator must be nonzero eventually. A regular fraction means that A_n and B_n are never simultaneously zero. Let g(b;λ)=G(0,b,λ;q). The continued fraction given by uₙ=(n ↦ b + l·q^n), dₙ=(n ↦ 1 - b) converges to g(b;λq)/g(b;λ), on the stated regularity and convergence range. Exact assumptions: |q| < 1; ∀ k, 1 + b·q^(k + 1) ≠ 0; G 0 b l q ≠ 0; regularCF ((n ↦ b + l·q^n)) (n ↦ 1 - b); |b| < 1. Differs from the printed source: We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. We add |b|<1: the constant tail has roots 1 and −b, so the stated G solution is the dominant one only in this regime. At q=1/2,b=2,λ=3/5, the two values disagree (numerical evidence, not a proof); the unrestricted printed claim is not stated. Independent pre-compile audit: Added `|b|<1` is necessary for the selected tail branch; unrestricted print fails numerically.
--
--   **Discrepancy from the printed source.** We make the inherited |q|<1 range and finite q-Pochhammer nonvanishing explicit. Our formulation excludes indeterminate simultaneous-zero finite continuants and requires the displayed q-series quotient denominator to be nonzero; convergence and eventual definedness remain conclusions. We add |b|<1: the constant tail has roots 1 and −b, so the stated G solution is the dominant one only in this regime. At q=1/2,b=2,λ=3/5, the two values disagree (numerical evidence, not a proof); the unrestricted printed claim is not stated. Independent pre-compile audit: Added `|b|<1` is necessary for the selected tail branch; unrestricted print fails numerically.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.3.1, p. 159, eq. (iii).

import Mathlib
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_3_1_iii (b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G 0 b l q ≠ 0) (hreg : ch6RegularCF ((fun n => b + l * q ^ n)) (fun _ => 1 - b)) (hbsmall : ‖b‖ < 1) :
    Summable (ch6Term 0 b l q) ∧
    Summable (ch6Term 0 b (l * q) q) ∧
    ch6HasCF true 1 ((fun n => b + l * q ^ n)) (fun _ => 1 - b) (ch6G 0 b (l * q) q / ch6G 0 b l q) := by sorry
end RamanujanLostNotebook.PartI
