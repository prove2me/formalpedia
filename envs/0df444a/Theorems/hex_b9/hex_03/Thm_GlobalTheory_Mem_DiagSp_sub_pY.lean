-- Prove2me | Theorems.hex_b9.hex_03.Thm_GlobalTheory_Mem_DiagSp_sub_pY
-- name    : GlobalTheory.Mem.DiagSp.sub_pY
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:29:11.714013+00:00
-- url     : https://prove2.me/theorems/b9033ee3-e6b7-5f83-804f-e1c2fcf2aed5
-- title:
--   Diag Sp: sub p Y
-- statement:
--   The Diag Sp construction uses the sub p Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagSingleSingle.lean#L163-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DiagSingleSingle.lean#L163-L166

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_9b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdelesStatement
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasSignatureDiagonalSgn
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DiagSp
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
open scoped TensorProduct
variable (R : Ranks)

theorem GlobalTheory.Mem.DiagSp.sub_pY (j : ℕ) : R.rankY j - pY R j = (R.m - j) / 2 := by sorry
