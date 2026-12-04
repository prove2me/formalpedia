-- Prove2me | Theorems.hex_76.hex_48.Thm_GlobalTheory_Orb_IsCharFn_of_isUnitEquiv
-- name    : GlobalTheory.Orb.IsCharFn.of_isUnitEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:23.564267+00:00
-- url     : https://prove2.me/theorems/76484077-6c4a-519b-b5e5-ec06fd17de7e
-- title:
--   Is Char Fn: of is Unit Equiv
-- statement:
--   The Is Char Fn construction uses the of is Unit Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L210-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L210-L211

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
variable {H n V W : Type} [Group H] [TopologicalSpace H] [Fintype n] [DecidableEq n] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [MeasurableSpace H]
  {ι : H →* Matrix n n ℂ} {μ : Measure H} {c : ℝ≥0}
variable [CompleteSpace V] [CompleteSpace W]

theorem GlobalTheory.Orb.IsCharFn.of_isUnitEquiv {π : H →* (V →L[ℂ] V)} {π' : H →* (W →L[ℂ] W)} (hπ : IsUnitEquiv π π') {Θ : H → ℂ}
    (h : IsCharFn ι μ π Θ) : IsCharFn ι μ π' Θ := by sorry
