-- Prove2me | Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_SaGen_CompactField_sigR_algebraMap_left
-- name    : GlobalTheory.CompanionTheory.SaGen.CompactField.sigR_algebraMap_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:52.166963+00:00
-- url     : https://prove2.me/theorems/580ee82f-a61c-521d-aae0-38855f8d792a
-- title:
--   Compact Field: sig R algebra Map left
-- statement:
--   The Compact Field construction uses the sig R algebra Map left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L152-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnisotropicUnitaryGroupCompact.lean#L152-L154

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_97.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnisotropicUnitaryGroupCompact
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.CompactField
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SaGen.CompactField.sigR_algebraMap_left (K : Type) [CommRing K] [Algebra F K] (σ : E →ₐ[F] E) (t : K) :
    sigR K σ (algebraMap K (K ⊗[F] E) t) = algebraMap K (K ⊗[F] E) t := by sorry
