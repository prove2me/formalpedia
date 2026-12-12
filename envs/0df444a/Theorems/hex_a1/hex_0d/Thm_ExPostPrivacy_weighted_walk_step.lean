-- Prove2me | Theorems.hex_a1.hex_0d.Thm_ExPostPrivacy_weighted_walk_step
-- name    : ExPostPrivacy.weighted_walk_step
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:38:51.94031+00:00
-- url     : https://prove2.me/theorems/a10def80-c8f4-50df-afbc-0c9cbbd6a5ab
-- title:
--   Propagation of a terminal Gaussian weight under a bridge step
-- statement:
--   Weight the descending Gaussian walk through index $n$ by the terminal Gaussian density of mean $a$ divided by the initial centered density. Appending one reverse bridge transition gives the walk through index $n+1$ with the analogous terminal weight. This identity concerns the reference walk alone and allows successive times to be equal.
-- source:
--   Supporting result for Whitehouse et al. https://arxiv.org/pdf/2206.07234 Appendix B, Lemma B.5. The reference-walk convention includes tied observation times.

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem weighted_walk_step {d : ℕ} (T : Clock d) (a : Vec d) (n : ℕ) :
    let γ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    (((referenceLaw T n).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time n y) (y n) / normalAt 0 (T.time 0 y) (y 0)))).prod γ).map
      (fun p : Trace d × Vec d =>
        let y := p.1
        let s : ℝ := T.time n y
        let t : ℝ := T.time (n+1) y
        fun i => if i ≤ n then y i else
          a + (t/s) • (y n - a) + Real.sqrt ((s-t)*t/s) • p.2) =
      (referenceLaw T (n+1)).withDensity (fun y => ENNReal.ofReal
        (normalAt a (T.time (n+1) y) (y (n+1)) / normalAt 0 (T.time 0 y) (y 0))) := by sorry

end ExPostPrivacy
