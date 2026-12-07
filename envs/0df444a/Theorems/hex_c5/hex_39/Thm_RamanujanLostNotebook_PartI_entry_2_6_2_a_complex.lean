-- Prove2me | Theorems.hex_c5.hex_39.Thm_RamanujanLostNotebook_PartI_entry_2_6_2_a_complex
-- name    : RamanujanLostNotebook.PartI.entry_2_6_2_a_complex
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:04.228595+00:00
-- url     : https://prove2.me/theorems/c539ead8-1a3e-4b1c-95ab-5718470f91dc
-- title:
--   Complex fifth-power relation for R(q)
-- statement:
--   Complex fifth-power relation for R(q). Entry 2.6.2, component a, printed p.81 / one-based PDF p.91.
--   For every complex z with Re(z)<0 let q=exp(z) and r=exp(z/5). (a;q)_j is the finite product of 1-a*q^k for 0<=k<j; chi(q)=prod_{k>=0}(1+q^(2*k+1)); phi(q)=sum_{j in Z}q^(j^2); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j and H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q). t1(z)=exp(z/6)*chi(-q)/chi(-q^5), s1(z)=phi(-q)/phi(-q^5); t2(z)=r*chi(-r)/chi(-q^5), s2(z)=phi(-r)/phi(-q^5). All products and sums have arguments in the open unit disk. Assertion, including nonvanishing conclusions: rrG (Complex.exp z) ≠ 0 ∧
--   rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
--   let q := Complex.exp z
--   let r := Complex.exp (z / 5)
--   let Rq := ch02R q r
--   let Rq2 := ch02R (q ^ 2) (r ^ 2)
--   let k := Rq * Rq2 ^ 2
--   Rq ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2
--   Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.2, component a, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.16), printed p.81 / PDF p.91. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
--   Book proof route: Fifth power of the first identity in (2.6.16), with the denominator (1+k)^2 cleared. The book does not prove (2.6.16); it quotes it from [39, Entry 24] and [63, Entry 1] (p.82), and substitutes this fifth-power form R^5(q)=k((1-k)/(1+k))^2 into Lemma 2.2.3 at the start of the proof (p.82).
--   Numerical evidence: fresh 50-digit evaluations, with products 1200/1800 (4000/6000 at q=-0.8+0.4i), theta indices through 60/90, and RR indices through 100/140. No proof, elaboration or certified tail bound is claimed.
--
--   **Discrepancy from the printed source.** Differs from the printed source: this is the branch-free algebraic companion to Entry 2.6.2, component a, rather than its selected radical or fractional-root formula. The assertion is based on (2.6.16), printed p.81 / PDF p.91. Compatible powers use q=exp(z) and r=exp(z/5) on Re(z)<0. It does not supply the printed root selection. The real formula remains separately recorded; global branch interpretation was confirmed by independent review.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.16).

import Mathlib
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_2_a_complex (z : ℂ) (hz : z.re < 0) :
    rrG (Complex.exp z) ≠ 0 ∧
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let Rq := ch02R q r
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    let k := Rq * Rq2 ^ 2
    Rq ^ 5 * (1 + k) ^ 2 = k * (1 - k) ^ 2 := by sorry
end RamanujanLostNotebook.PartI
