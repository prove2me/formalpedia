-- Prove2me | Theorems.hex_7e.hex_9d.Thm_GlobalTheory_CoefDuty_Take_isChoice_pull
-- name    : GlobalTheory.CoefDuty.Take.isChoice_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:19.806623+00:00
-- url     : https://prove2.me/theorems/7e9d03e8-e7d8-585d-8e8d-064c52188ee7
-- title:
--   Take: is Choice pull
-- statement:
--   The Take construction uses the is Choice pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoefRingTakenOfLocalisationCoefficientExte.lean#L124-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoefRingTakenOfLocalisationCoefficientExte.lean#L124-L132

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_33.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoefRingTakenOfLocalisationCoefficientExte
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.Take
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
variable {Γ₀ Γ₁ : Type} [Group Γ₀] [Group Γ₁] {X₀ X₁ : Type} {A : Type} [CommRing A] {n r t : ℕ}
variable (e : X₁ ≃ X₀) (γ : Γ₁ ≃* Γ₀)
variable [IsDomain A] [IsLocalRing A]
omit [IsLocalRing A]

theorem GlobalTheory.CoefDuty.Take.isChoice_pull {T : Subalgebra A (X₀ → A)}
    {rep : X₀ → (Γ₀ →* GL (Fin n) A)} {ρ : X₀ → (Γ₀ →* GL (Fin r) A)} {χ : ℕ → (Γ₀ →* Aˣ)} {π : X₁} {g : Γ₁} {L : ℕ}
    {eB e1 X0 : X₀ → Matrix (Fin n) (Fin n) A} (h : IsChoice t T rep ρ χ (e π) (γ g) L eB e1 X0) :
    IsChoice t (pullT e T) (pullR e γ rep) (pullR e γ ρ) (fun c => (χ c).comp γ.toMonoidHom) π g L
      (fun x => eB (e x)) (fun x => e1 (e x)) (fun x => X0 (e x)) := by sorry
