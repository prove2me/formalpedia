-- Prove2me | Theorems.hex_4c.hex_d8.Thm_RamanujanLostNotebook_PartI_lemma_15_7_4
-- name    : RamanujanLostNotebook.PartI.lemma_15_7_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:28.433418+00:00
-- url     : https://prove2.me/theorems/4cd8d0d9-3522-4432-8166-eb78c1c2b59a
-- title:
--   Differential equation on the increasing order-15 branch
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. v(q) in (15.7.1), p.349; distinct from the v of (15.7.30). The defining products converge and their denominator factors are nonzero for 0<q<1; definitions outside that domain are not source values. For 0<q<e^{−2π/√15}, v_15 is differentiable and v_15′(q)=F q * F (q ^ 3) * F (q ^ 5) * F (q ^ 15) times the positive square root of 1 - 10 * v - 13 * v ^ 2 + 10 * v ^ 3 + v ^ 4. Differs from the printed source: The source does not specify the real increasing branch. We require 0<q<exp(-2π/√15); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The source does not specify the real increasing branch. We require 0<q<exp(-2π/√15); v turns there and the printed positive-square-root formula fails beyond it (q=0.55 is a numerical counterexample). This branch restriction is ours; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.7.4, p. 350, unnumbered.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_87.hex_ef.Def_RamanujanLostNotebook_PartI_ch15_ch15V15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem lemma_15_7_4 (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 15)) :
    HasDerivAt ch15V15 (ch15F q * ch15F (q ^ 3) * ch15F (q ^ 5) * ch15F (q ^ 15) * Real.sqrt (1 - 10 * ch15V15 q - 13 * ch15V15 q ^ 2 + 10 * ch15V15 q ^ 3 + ch15V15 q ^ 4)) q := by sorry
end RamanujanLostNotebook.PartI
