-- Prove2me | Theorems.hex_b4.hex_d9.Thm_AddCircle_liftIco_coe_apply_of_periodic
-- name    : AddCircle.liftIco_coe_apply_of_periodic
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:52.249873+00:00
-- url     : https://prove2.me/theorems/b4d97268-b92d-5e3c-b9ef-6614c501a295
-- title:
--   Lift of a periodic function evaluated at a point
-- statement:
--   If $f$ is $p$-periodic then $\mathrm{liftIco}_{p,a} f([x]) = f(x)$ for every $x$. From the Carleson project.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/Topology/Instances/AddCircle/Defs.lean#L30-L32

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open AddCommGroup Set Function AddSubgroup TopologicalSpace
open Topology
variable {𝕜 B : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜]
open AddCircle
variable [Archimedean 𝕜] {p : 𝕜} [hp : Fact (0 < p)] (a a' : 𝕜) {f : 𝕜 → B} (hf : f.Periodic p)
include hf

theorem AddCircle.liftIco_coe_apply_of_periodic (x : 𝕜) : liftIco p a f ↑x = f x := by sorry
