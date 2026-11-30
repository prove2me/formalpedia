-- Prove2me | Theorems.hex_ad.hex_cf.Thm_GlobalTheory_CompanionTheory_SaGen_projB_sigR
-- name    : GlobalTheory.CompanionTheory.SaGen.projB_sigR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:29.975672+00:00
-- url     : https://prove2.me/theorems/adcfc937-e376-57d4-922e-50b1aa9558ee
-- title:
--   Sa Gen: proj B sig R
-- statement:
--   The Sa Gen construction uses the proj B sig R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialSupportOfLocalLift.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SpecialSupportOfLocalLift.lean#L20-L25

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_16.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpecialSupportOfLocalLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
variable {F E K : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [Field K] [Algebra F K]
  [TopologicalSpace K]

theorem GlobalTheory.CompanionTheory.SaGen.projB_sigR (P : PlaceMap F K) (σ : E →ₐ[F] E) (y : AF F ⊗[F] E) :
    projB P (sigR (AF F) σ y) = sigR K σ (projB P y) := by sorry
