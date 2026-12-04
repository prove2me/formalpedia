-- Prove2me | Theorems.hex_5c.hex_6b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_geo_620750641695
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_geo_620750641695
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:44.4526+00:00
-- url     : https://prove2.me/theorems/5c6be98d-8b70-5670-bcb9-6ff1efe03f0f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq geo 620750641695: P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq geo 620750641695
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq geo 620750641695 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth eq geo 620750641695 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L170-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L170-L181

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_geo_620750641695 (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hI : ∀ σ ∈ I, rho σ = 1) {N : ℕ} [NeZero N] (d : D →* Multiplicative (ZMod N))
    (hd : IsOpen (d.ker : Set D)) (hdI : ∀ σ ∈ I, d σ = 1)
    (hdφ : d φ = Multiplicative.ofAdd 1) (hN : rho φ ^ N = 1) {z : D → M} (hz : z ∈ Z1 rho)
    (hzI : ∀ σ ∈ I, z σ = 0) (hS : geo (rho φ) (z φ) N = 0) (g : D) :
    z g = geo (rho φ) (z φ) (deg d g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«eq_geo» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_eq_geo_620750641695
