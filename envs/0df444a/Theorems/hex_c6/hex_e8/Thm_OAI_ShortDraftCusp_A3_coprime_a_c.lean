-- Prove2me | Theorems.hex_c6.hex_e8.Thm_OAI_ShortDraftCusp_A3_coprime_a_c
-- name    : OAI.ShortDraftCusp.A3_coprime_a_c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:19:31.433197+00:00
-- url     : https://prove2.me/theorems/c6e8c4f5-90e7-45f3-86d8-f874875c9146
-- title:
--   Short Draft Cusp: A3 coprime a c
-- statement:
--   The Short Draft Cusp construction uses the A3 coprime a c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/LatticeCount.lean#L166-L169
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Arithmetic/LatticeCount.lean#L166-L169

import Definitions.hex_43.hex_71.Def_OAI_NumberTheory_DirichletL_GaussSum_RamifiedTracePhase
import Definitions.hex_6e.hex_9c.Def_OAI_NumberTheory_DirichletL_Arithmetic_LatticeCount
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
open OAI.ShortDraftCusp
variable {R : Type*} [CommRing R]

theorem OAI.ShortDraftCusp.A3_coprime_a_c (a b c d : R)
    (hdet : a * d - b * c = 1) : IsCoprime a c := by sorry
