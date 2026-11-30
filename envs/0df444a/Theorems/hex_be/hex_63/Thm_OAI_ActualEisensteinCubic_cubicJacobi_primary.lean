-- Prove2me | Theorems.hex_be.hex_63.Thm_OAI_ActualEisensteinCubic_cubicJacobi_primary
-- name    : OAI.ActualEisensteinCubic.cubicJacobi_primary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:19:32.79845+00:00
-- url     : https://prove2.me/theorems/be6327f6-9867-43c5-a6a3-8e46a03ac678
-- title:
--   Actual Eisenstein Cubic: cubic Jacobi primary
-- statement:
--   The Actual Eisenstein Cubic construction uses the cubic Jacobi primary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L656-L668
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L656-L668

import Definitions.hex_af.hex_13.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinIdeals
import Definitions.hex_8f.hex_15.Def_OAI_NumberTheory_DirichletL_Mellin_LogProfiles
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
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
open OAI.ActualEisensteinCubic
open NumberField

theorem OAI.ActualEisensteinCubic.cubicJacobi_primary (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) :
    ∃ z ∈ Algebra.adjoin ℤ {omega},
      jacobiSum (cubicChar P hgood) (cubicChar P hgood) =
        -1 + z * lambda ^ 2 := by sorry
