-- Prove2me | Theorems.hex_ce.hex_9d.Thm_GlobalTheory_CompanionTheory_SW_QuadMaxIdeal_eq_span_of_factor
-- name    : GlobalTheory.CompanionTheory.SW.QuadMaxIdeal.eq_span_of_factor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:00.412487+00:00
-- url     : https://prove2.me/theorems/ce9d0b32-c0a3-5551-8278-87eca8f7f273
-- title:
--   Quad Max Ideal: eq span of factor
-- statement:
--   The Quad Max Ideal construction uses the eq span of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAll.lean#L55-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderTwoPrimesAlmostAll.lean#L55-L75

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_44.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderTwoPrimesAlmostAll
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.SW.QuadMaxIdeal.eq_span_of_factor (hδ : δ * δ = ι D) (hsp : ∀ y : O, ∃ p q : R, y = ι p + ι q * δ)
    (s c : R) (π' : O) (hm : IsLocalRing.maximalIdeal R = Ideal.span {c})
    (hfac : (δ - ι s) * π' = ι c) {P : Ideal O} (hP : P.IsMaximal) (hπ : δ - ι s ∈ P) :
    P = Ideal.span {δ - ι s} := by sorry
