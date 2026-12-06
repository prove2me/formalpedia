-- Prove2me | Theorems.hex_90.hex_c7.Thm_RamanujanLostNotebook_PartI_entry_14_3_2
-- name    : RamanujanLostNotebook.PartI.entry_14_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:48:33.703374+00:00
-- url     : https://prove2.me/theorems/90c7df0e-f0aa-4e51-8d59-8f6c7d9ce942
-- title:
--   Two-point integral for the signed psi ratio
-- statement:
--   Differs from the printed source: Entry 14.3.2 (p.315) uses an indefinite integral without a chosen additive constant. We state its equivalent two-point identity for arbitrary q,q₀∈(0,1), retaining the value at q₀. This normalization is ours, following the book’s logarithmic derivative; no endpoint integral is assigned a divergent value. The independent pre-compile audit confirms this normalization: residual 1.02e−56 at (q,q₀)=(0.2,0.3), zero at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
--   For all q,q₀∈(0,1), q^(1/4)ψ(−q³)/ψ(−q) = q₀^(1/4)ψ(−q₀³)/ψ(−q₀) exp((1/4)∫_{q₀}^q φ(t)²φ(t³)² dt/t). Both denominators are nonzero and the integral exists.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Entry 14.3.2 (p.315) uses an indefinite integral without a chosen additive constant. We state its equivalent two-point identity for arbitrary q,q₀∈(0,1), retaining the value at q₀. This normalization is ours, following the book’s logarithmic derivative; no endpoint integral is assigned a divergent value. The independent pre-compile audit confirms this normalization: residual 1.02e−56 at (q,q₀)=(0.2,0.3), zero at (0.55,0.65), and zero when q=q₀=0.3 (55-digit working precision; numerical evidence, not a proof).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.2, p. 315.

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_2 (q q₀ : ℝ) (h0 : 0 < q) (h1 : q < 1) (h00 : 0 < q₀) (h01 : q₀ < 1) :
    (thetaPsi (-(q : ℂ))).re ≠ 0 ∧
    (thetaPsi (-(q₀ : ℂ))).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPhi (t : ℂ)).re ^ 2 * (thetaPhi ((t : ℂ) ^ 3)).re ^ 2 / t) MeasureTheory.volume q₀ q ∧
    Real.rpow q (1 / 4 : ℝ) * (thetaPsi (-(q : ℂ) ^ 3)).re /
      (thetaPsi (-(q : ℂ))).re =
      Real.rpow q₀ (1 / 4 : ℝ) * (thetaPsi (-(q₀ : ℂ) ^ 3)).re /
        (thetaPsi (-(q₀ : ℂ))).re *
        Real.exp ((1 / 4 : ℝ) * ∫ t in q₀..q, (thetaPhi (t : ℂ)).re ^ 2 * (thetaPhi ((t : ℂ) ^ 3)).re ^ 2 / t) := by sorry
end RamanujanLostNotebook.PartI
