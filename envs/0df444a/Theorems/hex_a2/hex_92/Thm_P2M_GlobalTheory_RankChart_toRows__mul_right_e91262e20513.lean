-- Prove2me | Theorems.hex_a2.hex_92.Thm_P2M_GlobalTheory_RankChart_toRows__mul_right_e91262e20513
-- name    : P2M_GlobalTheory_RankChart_toRows__mul_right_e91262e20513
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:45:28.101384+00:00
-- url     : https://prove2.me/theorems/a2926620-618f-5b95-8361-fef18be1a463
-- title:
--   P2 M Global Theory Rank Chart to Rows  mul right e91262e20513: P2 M Global Theory Rank Chart to Rows  mul right e91262e20513
-- statement:
--   The P2 M Global Theory Rank Chart to Rows  mul right e91262e20513 construction uses the P2 M Global Theory Rank Chart to Rows  mul right e91262e20513 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishes.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishes.lean#L20-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecompositionStatement
import Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartBoundedCoefficientsStatement
import Definitions.hex_c4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartShearInvarianceStatement
import Definitions.hex_a0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentationStatement
import Definitions.hex_07.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearFullRankVanishesStatement
import Definitions.hex_25.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContrBilinear
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBoxVanishes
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
open GlobalTheory GlobalTheory.RankChart
open GlobalTheory.SplitFlip GlobalTheory.LocMod.Inhab ValuativeRel Matrix
variable {k : Type} [Field k] {R T D : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D]

theorem P2M_GlobalTheory_RankChart_toRows__mul_right_e91262e20513 (Y : Matrix (R ⊕ T) D k) (h : Matrix D D k) : (Y * h).toRows₁ = Y.toRows₁ * h := by sorry

alias «GlobalTheory».«RankChart».«toRows₁_mul_right» := P2M_GlobalTheory_RankChart_toRows__mul_right_e91262e20513
