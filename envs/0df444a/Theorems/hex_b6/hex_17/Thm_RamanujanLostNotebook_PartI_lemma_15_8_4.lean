-- Prove2me | Theorems.hex_b6.hex_17.Thm_RamanujanLostNotebook_PartI_lemma_15_8_4
-- name    : RamanujanLostNotebook.PartI.lemma_15_8_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:10.314123+00:00
-- url     : https://prove2.me/theorems/b61735ab-3885-47e6-acd7-25ea6f328530
-- title:
--   Differential equation on the increasing order-14 branch
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) of (15.8.1), p.356. The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. For 0<q<e^{−2π/√14}, v_14 is differentiable and v_14′(q)=F q * F (q ^ 2) * F (q ^ 7) * F (q ^ 14) times the positive square root of 1 - 14 * v + 19 * v ^ 2 - 14 * v ^ 3 + v ^ 4. Differs from the printed source: The source does not specify the real increasing branch. We require 0<q<exp(-2π/√14); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The source does not specify the real increasing branch. We require 0<q<exp(-2π/√14); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.8.4, p. 358, unnumbered.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_c7.hex_16.Def_RamanujanLostNotebook_PartI_ch15_ch15V14
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem lemma_15_8_4 (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 14)) :
    HasDerivAt ch15V14 (ch15F q * ch15F (q ^ 2) * ch15F (q ^ 7) * ch15F (q ^ 14) * Real.sqrt (1 - 14 * ch15V14 q + 19 * ch15V14 q ^ 2 - 14 * ch15V14 q ^ 3 + ch15V14 q ^ 4)) q := by sorry
end RamanujanLostNotebook.PartI
