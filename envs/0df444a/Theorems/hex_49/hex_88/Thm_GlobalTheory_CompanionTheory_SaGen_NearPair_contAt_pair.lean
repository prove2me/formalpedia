-- Prove2me | Theorems.hex_49.hex_88.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_contAt_pair
-- name    : GlobalTheory.CompanionTheory.SaGen.NearPair.contAt_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:15:52.432369+00:00
-- url     : https://prove2.me/theorems/498801c0-135e-5e16-a67c-e2f8cb622711
-- title:
--   Near Pair: cont At pair
-- statement:
--   The Near Pair construction uses the cont At pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L198-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryQuadraticPairPerturbNearby.lean#L198-L207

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

theorem GlobalTheory.CompanionTheory.SaGen.NearPair.contAt_pair (c : R →+* R) (hc : Continuous c) (Jm : Matrix (Fin M) (Fin M) R) {P : Type} [TopologicalSpace P]
    (p₀ : P) (f g : P → Fin M → R) (s t : P → R) (hf : ContinuousAt f p₀) (hg : ContinuousAt g p₀)
    (hs : ContinuousAt s p₀) (ht : ContinuousAt t p₀) :
    ContinuousAt (fun p => qr c Jm (f p) (s p) * qr c Jm (g p) (t p)) p₀ := by sorry
