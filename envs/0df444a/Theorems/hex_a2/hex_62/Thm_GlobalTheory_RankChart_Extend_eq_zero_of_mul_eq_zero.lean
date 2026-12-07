-- Prove2me | Theorems.hex_a2.hex_62.Thm_GlobalTheory_RankChart_Extend_eq_zero_of_mul_eq_zero
-- name    : GlobalTheory.RankChart.Extend.eq_zero_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:00:05.784833+00:00
-- url     : https://prove2.me/theorems/a26282ca-81af-5499-be79-792d1addb222
-- title:
--   Extend: eq zero of mul eq zero
-- statement:
--   The Extend construction uses the eq zero of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L87-L96

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.RankChart GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab

theorem GlobalTheory.RankChart.Extend.eq_zero_of_mul_eq_zero {k R T D : Type} [Field k] [Fintype R] [Fintype T] [Fintype D]
    {Y₁ : Matrix R D k} (hY : Y₁.rank = Fintype.card R) {C : Matrix T R k} (h : C * Y₁ = 0) : C = 0 := by sorry
