-- Prove2me | Theorems.hex_a1.hex_67.Thm_SparseSDP_TwoSided_drawSphere_correct
-- name    : SparseSDP.TwoSided.drawSphere_correct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:48:57.057495+00:00
-- url     : https://prove2.me/theorems/a167c4bb-f9a6-5490-9da5-df13559dd77d
-- title:
--   The uniform sphere draw: law, unit norm and exact cost
-- statement:
--   For dimension $d$, the concrete normalized Gaussian sampler consumes exactly $d$ consecutive tape slots and charges $5d+2$ operations, from every starting cursor and counter. Its output has precisely the uniform sphere law defined by normalizing $d$ independent standard Gaussian variables:
--
--   $$
--   \mathcal L(\mathrm{drawSphere}(d))=\mathrm{Unif}(S^{d-1}).
--   $$
--
--   If $d>0$, its output has Euclidean norm one almost surely. These facts connect the independently drawn directions in Algorithm 7 to the published tape-based implementation and its operation counter.
-- source:
--   Brandão, Dalzell, Gilyén, Vasconcelos, Solving Sparse SDPs in Sublinear Time, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/197.pdf, Algorithm 7 line 10, p. 46, and running-time analysis p. 62. The exact charge refines the O(n) sphere-sampling charge of the concrete drawSphere implementation.

import Mathlib
import Definitions.hex_65.hex_b4.Def_SparseSDP_TwoSided_sphereLaw
open Matrix MeasureTheory SparseSDP.TwoSided

theorem SparseSDP.TwoSided.drawSphere_correct (d cur cnt : ℕ) :
    (∀ tape : SparseSDP.TwoSided.Tape,
      ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.2 = cur + d ∧
      ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).2 = cnt + 5 * d + 2) ∧
    SparseSDP.TwoSided.tapeLaw.map
      (fun tape => ((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.1) =
      SparseSDP.TwoSided.sphereLaw d ∧
    (d ≠ 0 → SparseSDP.TwoSided.tapeLaw
      {tape | l2 (((SparseSDP.TwoSided.drawSphere d).exec tape cur cnt).1.1) ≠ 1} = 0) := by sorry
