-- Prove2me | Theorems.hex_54.hex_b7.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5
-- name    : P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:56.793417+00:00
-- url     : https://prove2.me/theorems/54b724e4-8f86-5d4b-bce0-c5d5dfe4bbdf
-- title:
--   P2 M Global Theory Companion Theory Fc Conc T cls zero  8c17951490a5: P2 M Global Theory Companion Theory Fc Conc T cls zero  8c17951490a5
-- statement:
--   The P2 M Global Theory Companion Theory Fc Conc T cls zero  8c17951490a5 construction uses the P2 M Global Theory Companion Theory Fc Conc T cls zero  8c17951490a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L123-L126

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5 : cls μ (0 : Mat n → V) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«FcConcT».«cls_zero'» := P2M_GlobalTheory_CompanionTheory_FcConcT_cls_zero__8c17951490a5
