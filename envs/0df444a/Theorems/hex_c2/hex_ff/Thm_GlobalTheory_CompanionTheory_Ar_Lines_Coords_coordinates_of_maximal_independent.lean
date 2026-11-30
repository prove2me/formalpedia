-- Prove2me | Theorems.hex_c2.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Coords_coordinates_of_maximal_independent
-- name    : GlobalTheory.CompanionTheory.Ar.Lines.Coords.coordinates_of_maximal_independent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:38.406428+00:00
-- url     : https://prove2.me/theorems/c2ff183c-a882-5017-b7ab-3ce8f4c2fd0b
-- title:
--   Coords: coordinates of maximal independent
-- statement:
--   The Coords construction uses the coordinates of maximal independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LinearIndependentCoordinatesDenominator.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/LinearIndependentCoordinatesDenominator.lean#L117-L125

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_ef.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Coords
variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.CompanionTheory.Ar.Lines.Coords.coordinates_of_maximal_independent (L : Type) [Field L] [NumberField L] (M : Type)
    [AddCommGroup M] [Module (𝓞 L) M] [Module.Finite (𝓞 L) M] [Module.IsTorsionFree (𝓞 L) M]
    (i : ℕ) (f : Fin i → M) (hf : LinearIndependent (𝓞 L) f)
    (hi : i = Module.finrank (𝓞 L) M) :
    ∃ c : M →ₗ[𝓞 L] (Fin i → L), Function.Injective c ∧ (∀ j, c (f j) = Pi.single j 1) ∧
      ∀ x, ∃ (D : 𝓞 L) (a : Fin i → 𝓞 L), D ≠ 0 ∧ D • x = ∑ j, a j • f j ∧
        ∀ j, (D : L) * c x j = a j := by sorry
