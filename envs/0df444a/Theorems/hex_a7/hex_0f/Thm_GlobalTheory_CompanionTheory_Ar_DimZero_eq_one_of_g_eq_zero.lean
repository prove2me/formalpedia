-- Prove2me | Theorems.hex_a7.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_DimZero_eq_one_of_g_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.DimZero.eq_one_of_g_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:42:16.426288+00:00
-- url     : https://prove2.me/theorems/a70f0000-06be-5832-990a-1a85e3dc7685
-- title:
--   Dim Zero: eq one of g eq zero
-- statement:
--   The Dim Zero construction uses the eq one of g eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TrivialPolarizedAbelianPointEqOne.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TrivialPolarizedAbelianPointEqOne.lean#L43-L48

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_e2.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialPolarizedAbelianPointEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.DimZero

theorem GlobalTheory.CompanionTheory.Ar.DimZero.eq_one_of_g_eq_zero (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    (P : Out.PolAV (Spec (CommRingCat.of R))) (hg : P.g = 0) (z : sp (R₀ := R) R ⟶ P.A) :
    z = 1 := by sorry
