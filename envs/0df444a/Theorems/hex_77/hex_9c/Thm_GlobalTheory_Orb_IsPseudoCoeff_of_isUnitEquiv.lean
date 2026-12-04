-- Prove2me | Theorems.hex_77.hex_9c.Thm_GlobalTheory_Orb_IsPseudoCoeff_of_isUnitEquiv
-- name    : GlobalTheory.Orb.IsPseudoCoeff.of_isUnitEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:19:25.490305+00:00
-- url     : https://prove2.me/theorems/779cd744-571c-5f7b-9faf-da76bcce534f
-- title:
--   Is Pseudo Coeff: of is Unit Equiv
-- statement:
--   The Is Pseudo Coeff construction uses the of is Unit Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L213-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L213-L218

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

theorem GlobalTheory.Orb.IsPseudoCoeff.of_isUnitEquiv {D : H →* (V →L[ℂ] V)} {D' : H →* (W →L[ℂ] W)} (hD : IsUnitEquiv D D')
    {f : H → ℂ} (h : IsPseudoCoeff ι μ D f) : IsPseudoCoeff ι μ D' f := by sorry
