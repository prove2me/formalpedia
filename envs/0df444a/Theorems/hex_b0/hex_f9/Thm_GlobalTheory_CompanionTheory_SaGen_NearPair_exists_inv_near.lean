-- Prove2me | Theorems.hex_b0.hex_f9.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_exists_inv_near
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.exists_inv_near
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:49.787874+00:00
-- url     : https://prove2.me/theorems/b0f926c5-58e8-581c-82dc-b8074b347813
-- title:
--   Near Pair: exists inv near
-- statement:
--   The Near Pair construction uses the exists inv near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L118-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L118-L151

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

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.exists_inv_near {K R : Type} [NontriviallyNormedField K] [CommRing R] [Algebra K R] [Module.Finite K R]
    [TopologicalSpace R] [IsModuleTopology K R] (u₀ : R) (hu : IsUnit u₀) :
    ∃ g : R → R, ContinuousAt g u₀ ∧ ∀ᶠ u in 𝓝 u₀, u * g u = 1 := by sorry
