-- Prove2me | Theorems.hex_c2.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CPoint_FlatEig_mem_span_of_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.mem_span_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:19:14.559925+00:00
-- url     : https://prove2.me/theorems/c26171fe-a635-45f9-a5ea-91303f1d1cf5
-- title:
--   Flat Eig: mem span of mem
-- statement:
--   The Flat Eig construction uses the mem span of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FractionFieldEigenBasisDescends.lean#L111-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FractionFieldEigenBasisDescends.lean#L111-L130

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_d0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FractionFieldEigenBasisDescends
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.CPoint GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig

theorem GlobalTheory.CompanionTheory.Ar.Flat.CPoint.FlatEig.mem_span_of_mem {V K : Type} [CommRing V] [IsDomain V] [Field K] [Algebra V K]
    [IsFractionRing V K] {g n : ℕ} (W : Submodule K (Fin g → K)) (b : Fin n → Fin g → K)
    (hsp : Submodule.span V (Set.range b) = stdLat V K g ⊓ W.restrictScalars V) {u : Fin g → K}
    (hu : u ∈ W) : u ∈ Submodule.span K (Set.range b) := by sorry
