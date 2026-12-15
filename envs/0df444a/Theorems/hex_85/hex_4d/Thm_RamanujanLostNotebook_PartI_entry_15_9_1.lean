-- Prove2me | Theorems.hex_85.hex_4d.Thm_RamanujanLostNotebook_PartI_entry_15_9_1
-- name    : RamanujanLostNotebook.PartI.entry_15_9_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:00.567517+00:00
-- url     : https://prove2.me/theorems/854d7a8a-b25c-4f44-849e-aa3f2c2905fd
-- title:
--   Order-thirty-five algebraic integral
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) of (15.9.1), p.361. The editors replace the squared manuscript parameter by this parameter. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. For 0<q<e^{-2π/√35}, the convergent integral ∫₀^q tF(t)F(t⁵)F(t⁷)F(t³⁵)dt equals ∫₀^{v₃₅(q)}t/√[(1+t−t²)(1−5t−9t³−5t⁵−t⁶)]dt. Differs from the printed source: The source does not specify the real increasing branch. We require 0<q<exp(-2π/√35); v turns there. At q=0.55, the unrestricted positive-real-root / principal-angle integral expressions are defined real quantities but unequal: left side 0.074719947943796992028211760482419548171381547179261, right side 0.010193779288985363047915896811569372100295273735976 (item 1, closed by the coordinator on 2026-10-09). This branch restriction is ours; numerical evidence, not a proof. The editors’ v of (15.9.1) is the positive square root of the manuscript parameter; their reformulation is retained.
--
--   **Discrepancy from the printed source.** The source does not specify the real increasing branch. We require 0<q<exp(-2π/√35); v turns there. At q=0.55, the unrestricted positive-real-root / principal-angle integral expressions are defined real quantities but unequal: left side 0.074719947943796992028211760482419548171381547179261, right side 0.010193779288985363047915896811569372100295273735976 (item 1, closed by the coordinator on 2026-10-09). This branch restriction is ours; numerical evidence, not a proof. The editors’ v of (15.9.1) is the positive square root of the manuscript parameter; their reformulation is retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.9.1, p. 364, unnumbered.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_09.hex_63.Def_RamanujanLostNotebook_PartI_ch15_ch15V35
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_9_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 35)) :
    IntervalIntegrable (fun t : ℝ => t * ch15F t * ch15F (t ^ 5) * ch15F (t ^ 7) * ch15F (t ^ 35)) volume 0 q ∧
    IntervalIntegrable (fun t : ℝ => t / Real.sqrt ((1 + t - t ^ 2) * (1 - 5 * t - 9 * t ^ 3 - 5 * t ^ 5 - t ^ 6))) volume 0 (ch15V35 q) ∧
    (∫ t in 0..q, t * ch15F t * ch15F (t ^ 5) * ch15F (t ^ 7) * ch15F (t ^ 35)) = (∫ t in 0..(ch15V35 q), t / Real.sqrt ((1 + t - t ^ 2) * (1 - 5 * t - 9 * t ^ 3 - 5 * t ^ 5 - t ^ 6))) := by sorry
end RamanujanLostNotebook.PartI
