-- Prove2me | Theorems.hex_a6.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_sigR_invol__3d96aa941993
-- name    : P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_sigR_invol__3d96aa941993
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:59.162474+00:00
-- url     : https://prove2.me/theorems/a63e916d-2ddd-5375-9b3d-7197219d7a38
-- title:
--   P2 M Global Theory Companion Theory Sa Gen Near Pair sig R invol  3d96aa941993: P2 M Global Theory Companion Theory Sa Gen Near Pair sig R invol  3d96aa941993
-- statement:
--   The P2 M Global Theory Companion Theory Sa Gen Near Pair sig R invol  3d96aa941993 construction uses the P2 M Global Theory Companion Theory Sa Gen Near Pair sig R invol  3d96aa941993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L157-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L157-L162

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_sigR_invol__3d96aa941993 (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (K : Type) [CommRing K] [Algebra F K] (t : K ⊗[F] E) :
    sigR K σ (sigR K σ t) = t := by sorry

alias «GlobalTheory».«CompanionTheory».«SaGen».«NearPair».«sigR_invol'» := P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_sigR_invol__3d96aa941993
