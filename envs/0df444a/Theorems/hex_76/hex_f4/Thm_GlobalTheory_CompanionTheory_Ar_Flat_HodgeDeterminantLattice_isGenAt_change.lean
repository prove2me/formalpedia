-- Prove2me | Theorems.hex_76.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_isGenAt_change
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:28:28.775201+00:00
-- url     : https://prove2.me/theorems/76f49dfb-217f-41b0-b5e2-17f6c4c78d11
-- title:
--   Hodge Determinant Lattice: is Gen At change
-- statement:
--   The Hodge Determinant Lattice construction uses the is Gen At change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L126-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L126-L133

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_change {L : Lat ξ F} {u u' : Fin r → F} (hu : LinearIndependent Ω u) (hu' : LinearIndependent Ω u')
    {B : Matrix (Fin r) (Fin r) Ω} (hB : ∀ i, u' i = ∑ j, B i j • u j) {p : Cpt ξ} {s : Ω}
    (h : (detLat L u').IsGenAt p s) : (detLat L u).IsGenAt p (B.det * s) := by sorry
