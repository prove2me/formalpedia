-- Prove2me | Theorems.hex_c4.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_Orbit_orbit_abstract
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit.orbit_abstract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:48.656624+00:00
-- url     : https://prove2.me/theorems/c4439066-37d0-5b99-b2f9-1bb411f1dbad
-- title:
--   Orbit: orbit abstract
-- statement:
--   The Orbit construction uses the orbit abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeBound.lean#L85-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyHodgePrimeBound.lean#L85-L156

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Definitions.hex_cf.hex_13.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianSchemePointObjectStatement
import Definitions.hex_c6.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_EqOfSpecializes
import Definitions.hex_02.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnramifiedPrimeIdempotent
import Definitions.hex_01.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyHodgePrimeBound
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open NumberField

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.Orbit.orbit_abstract {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ NumberField.discr E) {T : Type} [Finite T] (t₀ : T)
    (φ : Equiv.Perm T) {k : Type} [Field k] (r : T → 𝓞 E →+* k) (hpk : (p : k) = 0)
    (hF : ∀ s a, r (φ s) a = (r s a) ^ p) :
    ∃ (Sg : Type) (_ : Fintype Sg) (e : Sg → T) (φ' : Equiv.Perm Sg) (F : Type) (_ : Field F) (_ : Fintype F)
      (_ : CharP F p) (pq : (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}) →+* F) (sc : F →+ (𝓞 E ⧸ Ideal.span {(p : 𝓞 E)}))
      (σ : Sg → F →+* k), t₀ ∈ Set.range e ∧ Function.Injective e ∧ (∀ τ, e (φ' τ) = φ (e τ)) ∧
        Function.Surjective pq ∧ (∀ τ a, r (e τ) a = σ τ (pq (Ideal.Quotient.mk _ a))) ∧
        (∀ t, (∀ a, r t a = 0 ↔ pq (Ideal.Quotient.mk _ a) = 0) → t ∈ Set.range e) ∧ IsSec pq sc := by sorry
