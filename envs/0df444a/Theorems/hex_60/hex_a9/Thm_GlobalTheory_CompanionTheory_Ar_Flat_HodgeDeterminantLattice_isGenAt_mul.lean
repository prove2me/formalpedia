-- Prove2me | Theorems.hex_60.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_isGenAt_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:27.5907+00:00
-- url     : https://prove2.me/theorems/60a9a834-d80c-42d8-92bd-ae486c712300
-- title:
--   Hodge Determinant Lattice: is Gen At mul
-- statement:
--   The Hodge Determinant Lattice construction uses the is Gen At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L118-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L118-L124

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.isGenAt_mul {M L : Lat ξ Ω} {c : Ω} {p : Cpt ξ} {t s : Ω} (hM : M.IsGenAt p t) (hL : L.IsGenAt p (c * t))
    (hs : M.IsGenAt p s) : L.IsGenAt p (c * s) := by sorry
