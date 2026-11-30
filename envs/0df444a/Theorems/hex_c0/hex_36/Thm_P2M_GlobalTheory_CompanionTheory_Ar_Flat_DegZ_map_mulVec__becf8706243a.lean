-- Prove2me | Theorems.hex_c0.hex_36.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_map_mulVec__becf8706243a
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_map_mulVec__becf8706243a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:52.253149+00:00
-- url     : https://prove2.me/theorems/c036132c-589e-50d0-a019-cbae346599a1
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Deg Z map mul Vec  becf8706243a: P2 M Global Theory Companion Theory Ar Flat Deg Z map mul Vec  becf8706243a
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Deg Z map mul Vec  becf8706243a construction uses the P2 M Global Theory Companion Theory Ar Flat Deg Z map mul Vec  becf8706243a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSubMemEigW.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSubMemEigW.lean#L58-L60

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegZ
open Module
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_map_mulVec__becf8706243a (f : R →+* S) (M : Matrix (Fin d) (Fin d) R) (v : Fin d → R) :
    (fun i => f (M.mulVec v i)) = (M.map f).mulVec fun i => f (v i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«DegZ».«map_mulVec'» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_DegZ_map_mulVec__becf8706243a
