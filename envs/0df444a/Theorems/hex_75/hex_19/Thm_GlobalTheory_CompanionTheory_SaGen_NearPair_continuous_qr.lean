-- Prove2me | Theorems.hex_75.hex_19.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_qr
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.continuous_qr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:15:48.643155+00:00
-- url     : https://prove2.me/theorems/75191e27-e003-5cc2-8e10-fd983beaf1a8
-- title:
--   Near Pair: continuous qr
-- statement:
--   The Near Pair construction uses the continuous qr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L190-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L190-L196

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
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.continuous_qr (c : R →+* R) (hc : Continuous c) (Jm : Matrix (Fin M) (Fin M) R) :
    Continuous fun q : (Fin M → R) × R => qr c Jm q.1 q.2 := by sorry
