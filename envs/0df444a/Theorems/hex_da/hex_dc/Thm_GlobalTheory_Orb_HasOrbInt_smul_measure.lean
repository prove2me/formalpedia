-- Prove2me | Theorems.hex_da.hex_dc.Thm_GlobalTheory_Orb_HasOrbInt_smul_measure
-- name    : GlobalTheory.Orb.HasOrbInt.smul_measure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:09:53.167028+00:00
-- url     : https://prove2.me/theorems/dadc3d2f-3918-5747-a55a-bf2e335c01b0
-- title:
--   Has Orb Int: smul measure
-- statement:
--   The Has Orb Int construction uses the smul measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L223-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableEmbeddingEquiv.lean#L223-L227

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

theorem GlobalTheory.Orb.HasOrbInt.smul_measure {γ : H} {dt : Measure (cent γ)} [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
    {f : H → ℂ} {x : ℂ} (h : HasOrbInt μ γ dt f x) (c : ℝ≥0) : HasOrbInt (c • μ) γ dt f (c * x) := by sorry
