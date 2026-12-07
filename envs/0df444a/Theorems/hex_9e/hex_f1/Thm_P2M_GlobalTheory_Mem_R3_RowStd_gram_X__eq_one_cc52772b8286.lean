-- Prove2me | Theorems.hex_9e.hex_f1.Thm_P2M_GlobalTheory_Mem_R3_RowStd_gram_X__eq_one_cc52772b8286
-- name    : P2M_GlobalTheory_Mem_R3_RowStd_gram_X__eq_one_cc52772b8286
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:42.060348+00:00
-- url     : https://prove2.me/theorems/9ef1a6cf-3f3b-5eb9-ab13-e361d13495ad
-- title:
--   P2 M Global Theory Mem R3 Row Std gram X  eq one cc52772b8286: P2 M Global Theory Mem R3 Row Std gram X  eq one cc52772b8286
-- statement:
--   The P2 M Global Theory Mem R3 Row Std gram X  eq one cc52772b8286 construction uses the P2 M Global Theory Mem R3 Row Std gram X  eq one cc52772b8286 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VvCastBVVRepr.lean#L143-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VvCastBVVRepr.lean#L143-L148

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamRdefEqSgTrue
import Definitions.hex_a3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowActSmulOfWeight
import Definitions.hex_2a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSelfDualLatticeCoordsIffIntegralPosSpace
import Definitions.hex_4d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VvCastBVVRepr
import Theorems.hex_6c.hex_b7.Thm_GlobalTheory_Mass_UnimodLoc_gram
import Theorems.hex_14.hex_e4.Thm_P2M_GlobalTheory_Mem_R3_RowDeco_gram_X__eq_one_bc71c893f492

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowStd
open GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem P2M_GlobalTheory_Mem_R3_RowStd_gram_X__eq_one_cc52772b8286 (X : Stages) {px : PreX X.B.toPre} (I : ColIn X.B px) (h : I.Ok) : X.toD7.sp.X'.gram = 1 := by sorry

alias «GlobalTheory».«Mem».«R3».«RowStd».«gram_X'_eq_one» := P2M_GlobalTheory_Mem_R3_RowStd_gram_X__eq_one_cc52772b8286
