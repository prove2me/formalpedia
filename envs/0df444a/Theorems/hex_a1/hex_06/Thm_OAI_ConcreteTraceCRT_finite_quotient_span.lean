-- Prove2me | Theorems.hex_a1.hex_06.Thm_OAI_ConcreteTraceCRT_finite_quotient_span
-- name    : OAI.ConcreteTraceCRT.finite_quotient_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:37:00.171531+00:00
-- url     : https://prove2.me/theorems/a1065432-043b-4031-ba86-6ddfb7292858
-- title:
--   Concrete Trace CRT: finite quotient span
-- statement:
--   The Concrete Trace CRT construction uses the finite quotient span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/EisensteinEmbedding.lean#L267-L271
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/EisensteinEmbedding.lean#L267-L271

import Definitions.hex_3c.hex_d4.Def_OAI_NumberTheory_DirichletL_ChineseRemainder_AdditiveCharacters
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
import Definitions.hex_78.hex_2d.Def_OAI_NumberTheory_DirichletL_GaussSum_ChineseRemainder
import Definitions.hex_47.hex_21.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinEmbedding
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
open OAI.ConcreteTraceCRT
open EisensteinEmbedding IdealGaussCRT

theorem OAI.ConcreteTraceCRT.finite_quotient_span {a : O} (ha : a ≠ 0) :
    Finite (O ⧸ Ideal.span {a}) := by sorry
