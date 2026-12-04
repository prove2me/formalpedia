-- Prove2me | Theorems.hex_b3.hex_d1.Thm_GlobalTheory_Orb_IsPseudoCoeff_smul_measure
-- name    : GlobalTheory.Orb.IsPseudoCoeff.smul_measure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:25.643047+00:00
-- url     : https://prove2.me/theorems/b3d1b4ca-ca13-57ee-8d81-cf1151a5ee7a
-- title:
--   Is Pseudo Coeff: smul measure
-- statement:
--   The Is Pseudo Coeff construction uses the smul measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L229-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L229-L240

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
variable [BorelSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H]
  [μ.IsHaarMeasure]

theorem GlobalTheory.Orb.IsPseudoCoeff.smul_measure (hc : c ≠ 0) {D : H →* (V →L[ℂ] V)} {f : H → ℂ} (h : IsPseudoCoeff ι μ D f) :
    IsPseudoCoeff ι (c • μ) D ((c : ℂ)⁻¹ • f) := by sorry
