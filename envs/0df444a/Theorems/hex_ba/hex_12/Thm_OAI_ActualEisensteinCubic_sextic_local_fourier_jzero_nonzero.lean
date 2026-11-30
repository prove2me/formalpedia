-- Prove2me | Theorems.hex_ba.hex_12.Thm_OAI_ActualEisensteinCubic_sextic_local_fourier_jzero_nonzero
-- name    : OAI.ActualEisensteinCubic.sextic_local_fourier_jzero_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:37:35.376373+00:00
-- url     : https://prove2.me/theorems/ba128444-6142-4d8a-930f-b1af0d0abca3
-- title:
--   Actual Eisenstein Cubic: sextic local fourier jzero nonzero
-- statement:
--   The Actual Eisenstein Cubic construction uses the sextic local fourier jzero nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/EisensteinEmbedding.lean#L432-L443
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/EisensteinEmbedding.lean#L432-L443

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
open OAI.ActualEisensteinCubic
open AddChar MulChar

theorem OAI.ActualEisensteinCubic.sextic_local_fourier_jzero_nonzero (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (ψ : AddChar (O ⧸ P) ℂ)
    (hψ : ψ.IsPrimitive) (h : O ⧸ P) (hh : h ≠ 0) :
    (∑ y : O ⧸ P,
      (((sexticChar P hgood).ringHomComp ringComplex) ^ 0) y * ψ (-h * y)) =
      -1 := by sorry
