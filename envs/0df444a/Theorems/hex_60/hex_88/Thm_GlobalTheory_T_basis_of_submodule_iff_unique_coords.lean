-- Prove2me | Theorems.hex_60.hex_88.Thm_GlobalTheory_T_basis_of_submodule_iff_unique_coords
-- name    : GlobalTheory.T.basis_of_submodule_iff_unique_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:37.893958+00:00
-- url     : https://prove2.me/theorems/6088ebcc-ff0e-5d32-a0db-18f9422729dd
-- title:
--   T: basis of submodule iff unique coords
-- statement:
--   The T construction uses the basis of submodule iff unique coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BasisOfSubmoduleIffUniqueCoordsStatement.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/BasisOfSubmoduleIffUniqueCoordsStatement.lean#L14-L17

import Mathlib
import Definitions.hex_f7.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BasisOfSubmoduleIffUniqueCoords
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_70.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BasisOfSubmoduleIffUniqueCoordsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.basis_of_submodule_iff_unique_coords : ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] (S : Submodule K W) (n : ℕ) (b : Fin n → W),
    (LinearIndependent K b ∧ Submodule.span K (Set.range b) = S) ↔
      (∀ i, b i ∈ S) ∧ ∀ e ∈ S, ∃! x : Fin n → K, e = ∑ i, x i • b i := by sorry
