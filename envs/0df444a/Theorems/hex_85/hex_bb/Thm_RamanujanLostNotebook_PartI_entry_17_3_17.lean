-- Prove2me | Theorems.hex_85.hex_bb.Thm_RamanujanLostNotebook_PartI_entry_17_3_17
-- name    : RamanujanLostNotebook.PartI.entry_17_3_17
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:11:07.046632+00:00
-- url     : https://prove2.me/theorems/85bbe096-4af4-412d-8b9d-55185b02bd80
-- title:
--   Degree-23 elliptic modular identity
-- statement:
--   Differs from the printed source: the manuscript version discussed on p.390 uses 2^(2/3)·C^(1/6) as its last term. We state the book’s corrected (17.3.13), with 2^(1/3)·C^(1/12); the correction is Andrews–Berndt’s. No new correction to the book’s displayed Entry is made. The manuscript alternative disagrees with the degree-23 samples; these computations are numerical evidence, not a proof. Independent pre-compile audit confirms the book’s displayed repair and unchanged formula: normalized residual at most 1.17e-96; rejected manuscript variant ranges from 4.51e-3 to 1.35e-1. For all squared real elliptic moduli 0<a,b<1, let K(x)=∫₀^(π/2)(1-x sin²(t))^(-1/2)dt and m=K(a)/K(b). Require 23K(1-a)/K(a)=K(1-b)/K(b). Write A=ab, B=(1-a)(1-b), C=AB, S=√((1+√A+√B)/2). All roots and fractional powers are positive real ones. Then S = (1+root(A,4)+root(B,4))/2+root(2,3)*root(C,12). Here root(x,n)=x^(1/n) and pow(x,p,d)=x^(p/d).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the manuscript version discussed on p.390 uses 2^(2/3)·C^(1/6) as its last term. We state the book’s corrected (17.3.13), with 2^(1/3)·C^(1/12); the correction is Andrews–Berndt’s. No new correction to the book’s displayed Entry is made. The manuscript alternative disagrees with the degree-23 samples; these computations are numerical evidence, not a proof. Independent pre-compile audit confirms the book’s displayed repair and unchanged formula: normalized residual at most 1.17e-96; rejected manuscript variant ranges from 4.51e-3 to 1.35e-1.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.17, p. 390, eq. (17.3.13).

import Mathlib
import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K

namespace RamanujanLostNotebook.PartI
theorem entry_17_3_17 (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 23 a b) :
    let A : ℝ := a * b;
    let B : ℝ := (1 - a) * (1 - b);
    let C : ℝ := A * B;
    let S : ℝ := Real.sqrt ((1 + Real.sqrt A + Real.sqrt B) / 2);
    S = ((((1 + (Real.rpow A (1 / 4 : ℝ))) + (Real.rpow B (1 / 4 : ℝ))) / 2) + ((Real.rpow 2 (1 / 3 : ℝ)) * (Real.rpow C (1 / 12 : ℝ)))) := by sorry
end RamanujanLostNotebook.PartI
