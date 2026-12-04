-- Prove2me | Theorems.hex_d9.hex_85.Thm_GlobalTheory_CompanionTheory_SW_QuadMaxIdeal_map_mem
-- name    : GlobalTheory.CompanionTheory.SW.QuadMaxIdeal.map_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:06:09.915459+00:00
-- url     : https://prove2.me/theorems/d985a9dd-0e88-5b05-b46b-f2c4233c9e75
-- title:
--   Quad Max Ideal: map mem
-- statement:
--   The Quad Max Ideal construction uses the map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAll.lean#L36-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAll.lean#L36-L53

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_44.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.QuadMaxIdeal
variable {R O : Type} [CommRing R] [CommRing O] [IsLocalRing R] (ι : R →+* O) (δ : O) (D : R)

theorem GlobalTheory.CompanionTheory.SW.QuadMaxIdeal.map_mem (hδ : δ * δ = ι D) (hsp : ∀ y : O, ∃ p q : R, y = ι p + ι q * δ)
    {P : Ideal O} (hP : P.IsMaximal) {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    ι r ∈ P := by sorry
