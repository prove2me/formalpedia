-- Prove2me | Theorems.hex_d6.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sum__c6050099ed8b
-- name    : P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sum__c6050099ed8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:07:43.782822+00:00
-- url     : https://prove2.me/theorems/d63ba593-3725-5c79-8cf4-dbdd207a1ca8
-- title:
--   P2 M Global Theory Companion Theory Fc Conc T cls sum  c6050099ed8b: P2 M Global Theory Companion Theory Fc Conc T cls sum  c6050099ed8b
-- statement:
--   The P2 M Global Theory Companion Theory Fc Conc T cls sum  c6050099ed8b construction uses the P2 M Global Theory Companion Theory Fc Conc T cls sum  c6050099ed8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L136-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcentrationTimeBound.lean#L136-L152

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

theorem P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sum__c6050099ed8b {ι : Type} (s : Finset ι) (F : ι → Mat n → V)
    (h : ∀ i ∈ s, MemLp (fun y : G n => F i y.val) 2 μ) :
    cls μ (fun g => ∑ i ∈ s, F i g) = ∑ i ∈ s, cls μ (F i) := by sorry

alias «GlobalTheory».«CompanionTheory».«FcConcT».«cls_sum'» := P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sum__c6050099ed8b
