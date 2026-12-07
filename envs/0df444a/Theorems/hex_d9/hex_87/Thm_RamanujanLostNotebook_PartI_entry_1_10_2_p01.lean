-- Prove2me | Theorems.hex_d9.hex_87.Thm_RamanujanLostNotebook_PartI_entry_1_10_2_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_10_2_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:47.105187+00:00
-- url     : https://prove2.me/theorems/d98739d8-9b95-4c9f-b347-de1ce881718f
-- title:
--   Local Ferrari expression for R(q)
-- statement:
--   Entry 1.10.2(a), printed p.45/PDF p.56. Local Ferrari expression for R(q). Here qC is q cast to ℂ; v=ch1R(3 log q), rho=eulerF(qC³)²/(qC eulerF(qC¹⁵)²), omega=exp(2πi/3); A1 and A2 are the omega and omega² radicands, B is the common term, and C is the displayed nested-radical term. ch1SquareRoot is the principal complex root. The exact Lean proposition is:
--    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
--    let qC : ℂ := q
--    let v : ℂ := ch1R (3 * (Real.log q : ℂ))
--    let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
--    let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
--    4 * ch1R (Real.log q : ℂ) =
--    -1 / v ^ 3
--    - ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho) / v)
--    + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega) / v)
--    + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v)
--   Differs from the printed source: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The printed principal-root expression fails at q=0.6; the proof selects a local root near q=0. The independent pre-compile audit found printed scaled residual 0.464173541042 at q=0.6, while its local version had maximum 5.47e-67 (66 agreeing decimal digits) at q=1e-8 and 0.2. Our independent 50-working-digit probes give repaired scaled residuals q=0.01: 6.1095112302013e-48 (47 supported decimal digits), q=0.1: 9.38338222639949e-51 (50 supported decimal digits), q=0.2: 4.39708062885373e-51 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we assert a positive real epsilon at most 1 and all real q with 0<q<epsilon, rather than a global 0<q<1 principal-root formula. The selected square-root branches follow the book proof near q→0+ (p.46 and p.51/PDF 62). The printed principal-root expression fails at q=0.6; the proof selects a local root near q=0. The independent pre-compile audit found printed scaled residual 0.464173541042 at q=0.6, while its local version had maximum 5.47e-67 (66 agreeing decimal digits) at q=1e-8 and 0.2. Our independent 50-working-digit probes give repaired scaled residuals q=0.01: 6.1095112302013e-48 (47 supported decimal digits), q=0.1: 9.38338222639949e-51 (50 supported decimal digits), q=0.2: 4.39708062885373e-51 (50 supported decimal digits); the q=0.6 global principal reading fails, and finite probes do not prove the existential epsilon.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.2, p. 45, eq. (1.10.6).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_10_2_p01 :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
      let qC : ℂ := q
      let v : ℂ := ch1R (3 * (Real.log q : ℂ))
      let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
      4 * ch1R (Real.log q : ℂ) =
        -1 / v ^ 3
        - ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho) / v)
        + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega) / v)
        + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v) := by sorry
end RamanujanLostNotebook.PartI
