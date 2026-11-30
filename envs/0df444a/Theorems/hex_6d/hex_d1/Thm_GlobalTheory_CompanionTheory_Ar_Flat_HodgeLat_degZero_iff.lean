-- Prove2me | Theorems.hex_6d.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_degZero_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.degZero_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:28:32.944168+00:00
-- url     : https://prove2.me/theorems/6dd1fc96-2d05-5a25-8f9f-1bc9a796b942
-- title:
--   Hodge Lat: deg Zero iff
-- statement:
--   The Hodge Lat construction uses the deg Zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L279-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L279-L283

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
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.degZero_iff {u : Fin r → V × Module.Dual Ω V} (hu : LinearIndependent Ω u)
    (hsp : Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ) (ϖ : Ω) :
    𝓗.DegZero σ ϖ ↔ NumTrivMod (detLat (𝓗.quot σ) u) ϖ := by sorry
