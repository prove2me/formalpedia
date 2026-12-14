-- Prove2me | Theorems.hex_d3.hex_b9.Thm_RamanujanLostNotebook_PartI_lemma_1_10_1_p05
-- name    : RamanujanLostNotebook.PartI.lemma_1_10_1_p05
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:07.413842+00:00
-- url     : https://prove2.me/theorems/d3b9efe5-a54a-4ba3-a8d2-52ad0d86931b
-- title:
--   Local plus radical identity, third stage
-- statement:
--   Lemma 1.10.1, plus case of (1.10.11), printed p.45/PDF p.56. Local plus radical identity, third stage. Here qC is q cast to ℂ; v=ch1R(3 log q), rho=eulerF(qC³)²/(qC eulerF(qC¹⁵)²), omega=exp(2πi/3); A1 and A2 are the omega and omega² radicands, B is the common term, and C is the displayed nested-radical term. ch1SquareRoot is the principal complex root. The exact Lean proposition is:
--    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
--    let qC : ℂ := q
--    let v : ℂ := ch1R (3 * (Real.log q : ℂ))
--    let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
--    let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
--    let A1 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega) / v
--    let A2 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v
--    let B : ℂ := 2 / v ^ 6 - 16 / v + 4 * rho / v
--    let C : ℂ :=
--    2 / v ^ 3 * ch1SquareRoot (1 / v ^ 6 - 4 * rho / v - 8 / v) -
--    8 * (1 - rho + 2 * v ^ 5) /
--    (v * ch1SquareRoot (1 - 8 * v ^ 5 - 4 * rho * v ^ 5))
--    ch1SquareRoot A1 + ch1SquareRoot A2 = ch1SquareRoot (B + C)
--   Differs from the printed source: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The printed global principal-root reading fails at q=0.6; the proof selects a local root near q=0. The independent pre-compile audit found printed scaled residual 1.03315799323 at q=0.6, while its local version had maximum 1.13e-82 (81 agreeing decimal digits) at q=1e-8 and 0.2. Our independent 50-working-digit probes give repaired scaled residuals q=0.01: 1.37482584148622e-51 (50 supported decimal digits), q=0.1: 2.09892498551083e-53 (50 supported decimal digits), q=0.2: 0.0 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The printed global principal-root reading fails at q=0.6; the proof selects a local root near q=0. The independent pre-compile audit found printed scaled residual 1.03315799323 at q=0.6, while its local version had maximum 1.13e-82 (81 agreeing decimal digits) at q=1e-8 and 0.2. Our independent 50-working-digit probes give repaired scaled residuals q=0.01: 1.37482584148622e-51 (50 supported decimal digits), q=0.1: 2.09892498551083e-53 (50 supported decimal digits), q=0.2: 0.0 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.1, p. 45, eq. (1.10.11) plus.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_1_10_1_p05 :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
      let qC : ℂ := q
      let v : ℂ := ch1R (3 * (Real.log q : ℂ))
      let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
      let A1 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega) / v
      let A2 : ℂ := 1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v
      let B : ℂ := 2 / v ^ 6 - 16 / v + 4 * rho / v
      let C : ℂ :=
        2 / v ^ 3 * ch1SquareRoot (1 / v ^ 6 - 4 * rho / v - 8 / v) -
          8 * (1 - rho + 2 * v ^ 5) /
            (v * ch1SquareRoot (1 - 8 * v ^ 5 - 4 * rho * v ^ 5))
      ch1SquareRoot A1 + ch1SquareRoot A2 = ch1SquareRoot (B + C) := by sorry
end RamanujanLostNotebook.PartI
