-- Prove2me | Theorems.hex_56.hex_0e.Thm_P2M_GlobalTheory_RankChart_continuous_toRows__fun_ca80252500a4
-- name    : P2M_GlobalTheory_RankChart_continuous_toRows__fun_ca80252500a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T00:46:26.015279+00:00
-- url     : https://prove2.me/theorems/560e7788-d692-5b93-8b9f-1a0f90ce4962
-- title:
--   P2 M Global Theory Rank Chart continuous to Rows  fun ca80252500a4: P2 M Global Theory Rank Chart continuous to Rows  fun ca80252500a4
-- statement:
--   The P2 M Global Theory Rank Chart continuous to Rows  fun ca80252500a4 construction uses the P2 M Global Theory Rank Chart continuous to Rows  fun ca80252500a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishes.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFormFullRankBoxVanishes.lean#L59-L60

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
variable [TopologicalSpace k] [IsTopologicalRing k]

theorem P2M_GlobalTheory_RankChart_continuous_toRows__fun_ca80252500a4 : Continuous (fun Y : Matrix (R ⊕ T) D k => Y.toRows₁) := by sorry

alias «GlobalTheory».«RankChart».«continuous_toRows₁_fun» := P2M_GlobalTheory_RankChart_continuous_toRows__fun_ca80252500a4
