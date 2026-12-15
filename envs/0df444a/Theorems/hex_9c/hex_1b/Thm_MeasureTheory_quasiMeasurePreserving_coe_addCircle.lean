-- Prove2me | Theorems.hex_9c.hex_1b.Thm_MeasureTheory_quasiMeasurePreserving_coe_addCircle
-- name    : MeasureTheory.quasiMeasurePreserving_coe_addCircle
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:58.473574+00:00
-- url     : https://prove2.me/theorems/9c1ba073-596c-5287-b000-95185d150e2e
-- title:
--   The projection R to R/TZ is quasi-measure-preserving
-- statement:
--   The quotient map $\mathbb R\to\mathbb R/T\mathbb Z$, $x\mapsto [x]$, is quasi-measure-preserving for Lebesgue measure and the Haar measure on the circle. From the Carleson project.
--
--   **Credit.** This result and its proof come from the Carleson formalisation project (F. van Doorn et al., https://github.com/fpvandoorn/carleson, Apache 2.0), vendored at commit d72f761. It is uploaded here as a dependency of Young's convolution inequality in the formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
-- source:
--   https://github.com/fpvandoorn/carleson/blob/d72f76109042c94be86fae41b6bea9c7ebeda70d/Carleson/ToMathlib/MeasureTheory/Integral/Periodic.lean#L116-L120

import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique

open Set Function MeasureTheory MeasureTheory.Measure TopologicalSpace AddSubgroup intervalIntegral
open scoped MeasureTheory NNReal ENNReal
open scoped Convolution
open MeasureTheory
open AddCircle
variable {E : Type*} (T a : ℝ) [hT : Fact (0 < T)] {f : ℝ → E}

theorem MeasureTheory.quasiMeasurePreserving_coe_addCircle :
    QuasiMeasurePreserving (fun (x : ℝ) ↦ (x : AddCircle T)) := by sorry
