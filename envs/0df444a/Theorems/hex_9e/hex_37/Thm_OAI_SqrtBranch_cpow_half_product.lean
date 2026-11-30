-- Prove2me | Theorems.hex_9e.hex_37.Thm_OAI_SqrtBranch_cpow_half_product
-- name    : OAI.SqrtBranch.cpow_half_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:45:48.98323+00:00
-- url     : https://prove2.me/theorems/9e3773c4-9ca8-4c43-9eda-696a9f2e2d26
-- title:
--   Sqrt Branch: cpow half product
-- statement:
--   The Sqrt Branch construction uses the cpow half product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L59-L77
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L59-L77

import Definitions.hex_87.hex_0e.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianDualLimit
import Definitions.hex_30.hex_d3.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianFiberMass
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open OAI.SqrtBranch
open Complex

theorem OAI.SqrtBranch.cpow_half_product {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    a ^ (1 / 2 : ℂ) * (((r : ℂ) / a) ^ (1 / 2 : ℂ)) =
      (r : ℂ) ^ (1 / 2 : ℂ) := by sorry
