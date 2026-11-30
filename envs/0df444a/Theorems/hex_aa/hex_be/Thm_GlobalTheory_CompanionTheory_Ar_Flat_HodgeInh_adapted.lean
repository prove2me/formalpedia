-- Prove2me | Theorems.hex_aa.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_adapted
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.adapted
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:47:16.110561+00:00
-- url     : https://prove2.me/theorems/aabe41c9-8fae-489c-829f-6093dda99b1d
-- title:
--   Hodge Inh: adapted
-- statement:
--   The Hodge Inh construction uses the adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L508-L518
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L508-L518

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
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
variable {Ω : Type} [Field Ω] {E : Type} [Field E] [NumberField E]
variable (σ : E →+* Ω) (bar : 𝓞 E ≃+* 𝓞 E) (ω : 𝓞 E)
variable {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.adapted (σ' : E →+* Ω) (hω : ω - bar ω ≠ 0) (h : ∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) :
    IsAdapted (actH σ bar) σ (p := 1) (q := 0) (fun _ => 1) Fin.elim0 (fun _ => (1, 0)) ∧
    IsAdapted (actH σ bar) σ' (p := 0) (q := 1) Fin.elim0 (fun _ => 1) (fun _ => (0, LinearMap.id)) ∧
    ¬ ∃ u, IsAdapted (actH σ bar) σ (p := 0) (q := 1) Fin.elim0 (fun _ => 1) u := by sorry
