-- Prove2me | Theorems.hex_ad.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_exists_frame_of_isGenAt
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.exists_frame_of_isGenAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:30:07.37139+00:00
-- url     : https://prove2.me/theorems/ad8d1cf4-9d6d-40a4-a2e9-4d9089309f23
-- title:
--   Hodge Determinant Lattice: exists frame of is Gen At
-- statement:
--   The Hodge Determinant Lattice construction uses the exists frame of is Gen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L113-L116

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.exists_frame_of_isGenAt {L : Lat ξ F} {u : Fin r → F} {p : Cpt ξ} {s : Ω} (h : (detLat L u).IsGenAt p s) :
    ∃ A : Matrix (Fin r) (Fin r) Ω, L.IsFrameAt (fun i => ∑ j, A i j • u j) p := by sorry
