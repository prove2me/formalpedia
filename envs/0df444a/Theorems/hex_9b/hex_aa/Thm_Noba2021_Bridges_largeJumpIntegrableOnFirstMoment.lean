-- Prove2me | Theorems.hex_9b.hex_aa.Thm_Noba2021_Bridges_largeJumpIntegrableOnFirstMoment
-- name    : Noba2021.Bridges.largeJumpIntegrableOnFirstMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:13:02.121282+00:00
-- url     : https://prove2.me/theorems/9baa787a-bbc4-5039-8a47-4245cb13f90f
-- title:
--   Large-jump generator integrability
-- statement:
--   Linear growth of the test function and a first absolute moment on the large-jump region imply absolute integrability of the generator integrand there.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Set Noba2021
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.largeJumpIntegrableOnFirstMoment (μ : Measure ℝ) (f d : ℝ → ℝ) (x : ℝ)
    (hf : Cline1 f d)
    (hm : Integrable (fun z : ℝ => |z|) (μ.restrict {z : ℝ | 1 ≤ |z|})) :
    Integrable (jumpIntegrand f d x) (μ.restrict {z : ℝ | 1 ≤ |z|}) := by sorry
