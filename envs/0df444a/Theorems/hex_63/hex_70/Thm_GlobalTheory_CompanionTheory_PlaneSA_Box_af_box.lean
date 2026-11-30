-- Prove2me | Theorems.hex_63.hex_70.Thm_GlobalTheory_CompanionTheory_PlaneSA_Box_af_box
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Box.af_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:05:27.632539+00:00
-- url     : https://prove2.me/theorems/63704a61-23cc-599c-bbea-bbfe54024a68
-- title:
--   Box: af box
-- statement:
--   The Box construction uses the af box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhood.lean#L12-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionNeighbourhood.lean#L12-L73

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Box
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PlaneSA.Box.af_box (x : Af F) (W : Set (Af F)) (hW : W ∈ 𝓝 x) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∃ U : (v : HeightOneSpectrum (𝓞 F)) → Set (v.adicCompletion F),
      (∀ v, U v ∈ 𝓝 (x v)) ∧
      (∀ v, v ∉ S → U v ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) ∧
      ∀ y : Af F, (∀ v ∈ S, y v ∈ U v) →
        (∀ v, v ∉ S → y v ∈ (v.adicCompletionIntegers F : Set (v.adicCompletion F))) → y ∈ W := by sorry
