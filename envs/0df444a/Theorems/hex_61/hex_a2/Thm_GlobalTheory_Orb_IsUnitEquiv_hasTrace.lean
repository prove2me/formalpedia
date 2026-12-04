-- Prove2me | Theorems.hex_61.hex_a2.Thm_GlobalTheory_Orb_IsUnitEquiv_hasTrace
-- name    : GlobalTheory.Orb.IsUnitEquiv.hasTrace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:10:24.535983+00:00
-- url     : https://prove2.me/theorems/61a2a23c-af93-5e39-a48a-761ecadb66b1
-- title:
--   Is Unit Equiv: has Trace
-- statement:
--   The Is Unit Equiv construction uses the has Trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L59-L70

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {H H' V W : Type} [Group H] [Group H'] [MeasurableSpace H] [MeasurableSpace H']
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable [CompleteSpace V] [CompleteSpace W]

theorem GlobalTheory.Orb.IsUnitEquiv.hasTrace {π : H →* (V →L[ℂ] V)} {π' : H →* (W →L[ℂ] W)} (h : IsUnitEquiv π π') {μ : Measure H}
    {f : H → ℂ} {c : ℂ} (ht : HasTrace (repOp π μ f) c) : HasTrace (repOp π' μ f) c := by sorry
