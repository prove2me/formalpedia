-- Prove2me | Theorems.hex_97.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeInh_detLat_hodge
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.detLat_hodge
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:30:38.301242+00:00
-- url     : https://prove2.me/theorems/978a3c67-589e-449e-a178-8058bea19c4d
-- title:
--   Hodge Inh: det Lat hodge
-- statement:
--   The Hodge Inh construction uses the det Lat hodge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L481-L494
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LinearIndependentEigProj.lean#L481-L494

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
variable (hA : ∀ p a, chi σ a ∈ regAt ξ p) (h2 : Module.finrank ℚ E = 2)
    (hω : ω - bar ω ≠ 0) (hdvd : ∀ a, ω - bar ω ∣ a - bar a) (L : Lat ξ Ω) (HL : Lat ξ (Ω × Module.Dual Ω Ω))
    (hloc : ∀ p : Cpt ξ, ∃ U : X.Opens, p.1 ∈ U ∧ ∃ t : Ω, t ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U →
      L q = Submodule.span (regAt ξ q) {t} ∧ HL q = latH (regAt ξ q) (chi σ (ω - bar ω)) t)

theorem GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.detLat_hodge :
    detLat ((hodge σ bar ω hA h2 hω hdvd L HL hloc).quot σ) (fun _ : Fin 1 => (1, 0)) = L := by sorry
