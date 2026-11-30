-- Prove2me | Theorems.hex_c1.hex_32.Thm_GlobalTheory_CompanionTheory_TensHkSum_apply_out_mk
-- name    : GlobalTheory.CompanionTheory.TensHkSum.apply_out_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:08.986314+00:00
-- url     : https://prove2.me/theorems/c132a856-8cf6-524a-a406-b7d823274ffb
-- title:
--   Tens Hk Sum: apply out mk
-- statement:
--   The Tens Hk Sum construction uses the apply out mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorHecke.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorHecke.lean#L65-L71

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_81.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensHkSum
open PositivityTheory.Rg.BcB.F.Tail.PExp
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensHkSum.apply_out_mk {X : Type} (K : Subgroup G) (Φ : G → X) (hΦ : ∀ x, ∀ k ∈ K, Φ (x * k) = Φ x) (x : G) :
    Φ (QuotientGroup.mk x : G ⧸ K).out = Φ x := by sorry
