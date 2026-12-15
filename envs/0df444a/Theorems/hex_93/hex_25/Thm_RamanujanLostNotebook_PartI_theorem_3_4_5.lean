-- Prove2me | Theorems.hex_93.hex_25.Thm_RamanujanLostNotebook_PartI_theorem_3_4_5
-- name    : RamanujanLostNotebook.PartI.theorem_3_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:20:00.247152+00:00
-- url     : https://prove2.me/theorems/9325c3f8-3856-49ca-8c42-25ea225ae430
-- title:
--   Negative cubic value from G class invariants
-- statement:
--   (a;q)_∞=∏_{k≥0}(1-a q^k); thetaChi(q)=(-q;q²)_∞; ch03Cubic(r) is the continued-fraction limit r/(1+(r³+r⁶)/(1+(r⁶+r¹²)/(1+…))); ch03CubicReal(q)=ch03Cubic(signed real cube root of q); ch03ClassG(n)=2^(-1/4) exp(π√n/24) thetaChi(exp(-π√n)). For parameters (n : ℚ) (hn : 0 < n) (hn1 : 1 ≤ n). Let p=ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4. Then ch03CubicReal (-Real.exp (-Real.pi * Real.sqrt (n : ℝ))) = -Real.sqrt ((p - Real.sqrt (p ^ 2 - 1)) / (p + Real.sqrt (p ^ 2 - 4))) * (Real.sqrt ((p ^ 2 - 2 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2) - Real.sqrt ((p ^ 2 - 4 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2)). The conclusion also asserts all displayed denominator nonvanishing and the required series, products and continued fractions converge. Differs from the printed source: Theorem 3.4.5 omits n≥1 in its heading; we retain the n≥1 hypothesis of Theorem 3.4.3 used in its proof. For n<1 the choice in (3.4.20) switches branches. At n=1/4 the printed expression fails numerically; numerical evidence is not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Theorem 3.4.5 omits n≥1 in its heading; we retain the n≥1 hypothesis of Theorem 3.4.3 used in its proof. For n<1 the choice in (3.4.20) switches branches. At n=1/4 the printed expression fails numerically; numerical evidence is not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.4.5, p. 103.

import Mathlib
import Definitions.hex_05.hex_0c.Def_RamanujanLostNotebook_PartI_ch03_ch03ClassG
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_aa.hex_c2.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicReal
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_cd.hex_87.Def_RamanujanLostNotebook_PartI_ch03_ch03SignedRoot
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_3_4_5 (n : ℚ) (hn : 0 < n) (hn1 : 1 ≤ n) :
  let p : ℝ := ch03ClassG n ^ 4 + 1 / ch03ClassG n ^ 4
  (((ch03ClassG n) ^ 4) ≠ 0) ∧
  (ch03CubicConverges ((ch03SignedRoot (-(Real.exp ((-Real.pi) * (Real.sqrt (n : ℝ)))))) : ℂ)) ∧
  ((p + (Real.sqrt ((p ^ 2) - 4))) ≠ 0) ∧
  (Multipliable (fun k : ℕ => 1 - (-((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ)) * (((Real.exp (-Real.pi * Real.sqrt (n : ℝ))) : ℂ) ^ 2) ^ k)) ∧
  (ch03CubicReal (-Real.exp (-Real.pi * Real.sqrt (n : ℝ))) = -Real.sqrt ((p - Real.sqrt (p ^ 2 - 1)) / (p + Real.sqrt (p ^ 2 - 4))) * (Real.sqrt ((p ^ 2 - 2 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2) - Real.sqrt ((p ^ 2 - 4 + Real.sqrt ((p ^ 2 - 1) * (p ^ 2 - 4))) / 2))) := by sorry
end RamanujanLostNotebook.PartI
