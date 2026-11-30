-- Prove2me | Theorems.hex_51.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HT_TowerPoint_exists_point
-- name    : GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.exists_point
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:19.134342+00:00
-- url     : https://prove2.me/theorems/51219c9f-105a-50b8-9705-969650233d5c
-- title:
--   Tower Point: exists point
-- statement:
--   The Tower Point construction uses the exists point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L79-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PolarisedDivisibleGroupExists.lean#L79-L205

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_9c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CompleteIntegersPropertiesStatement
import Definitions.hex_76.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedLatticeTowerExistsStatement
import Definitions.hex_00.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupFromTowerStatement
import Definitions.hex_34.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerCompatibilityStatement
import Definitions.hex_ea.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerDualStatement
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DivisibleGroupTowerFreeStatement
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_67.hex_f7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisRest
import Definitions.hex_30.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PolarisedDivisibleGroupExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TowerPoint
open Module
variable {C O : Type} [Field C] [CommRing O] [IsDomain O] [Algebra O C] [IsFractionRing O C]
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.HT.TowerPoint.exists_point {c : E ≃+* E} {κ : O} {N : ℕ} {La : Type} [AddCommGroup La] [Module (𝓞 E) La]
    {EF : La →ₗ[ℤ] La →ₗ[ℤ] ℤ} {u : Fin N → La} {L : Type} [AddCommGroup L] [Module O L]
    [Module.Free O L] [Module.Finite O L] (ρL : 𝓞 E →+* Module.End O L)
    (ρ : 𝓞 E →+* Module.End C (C ⊗[ℤ] La)) (T : Submodule O (C ⊗[ℤ] La))
    (e : C ⊗[ℤ] La →ₗ[C] C ⊗[ℤ] La →ₗ[C] C)
    (hρ : ∀ (a : 𝓞 E) (x : La), ρ a (1 ⊗ₜ x) = 1 ⊗ₜ (a • x))
    (hT : T = Submodule.span O (Set.range fun x : La => (1 : C) ⊗ₜ[ℤ] x))
    (hfree : IsFreeOn ρ T (fun i => 1 ⊗ₜ u i))
    (he : ∀ x y : La, e (1 ⊗ₜ x) (1 ⊗ₜ y) = (EF x y : C))
    (halt : ∀ x, e x x = 0) (hnd : ∀ y, (∀ x, e x y = 0) → y = 0) (hperf : dualLat e T = T)
    (hadj : ∀ (a : 𝓞 E) x y, e (ρ a x) y = e x (ρ (RingOfIntegers.mapRingEquiv c a) y))
    {M : Type} [AddCommGroup M] [Module O M] (inc : M →ₗ[O] C ⊗[ℤ] La) (gen : La →+ M)
    (hinc : ∀ a, inc (gen a) = 1 ⊗ₜ a) (hgen : Submodule.span O (Set.range gen) = ⊤)
    (D : M →ₗ[O] Module.Dual O L) (B : M →ₗ[O] M →ₗ[O] O)
    (hB : ∀ a b, B (gen a) (gen b) = (EF a b : O))
    (hlin : ∀ (a : 𝓞 E) x, D (gen (a • x)) = D (gen x) ∘ₗ ρL (RingOfIntegers.mapRingEquiv c a))
    (hκ : ∀ w, ∃ m, D m = κ • w) (hκ0 : algebraMap O C κ ≠ 0)
    (hlag : ∀ x, D x = 0 ↔ ∀ y, D y = 0 → B x y = 0) :
    ∃ P : HTPoint C O c κ N (C ⊗[ℤ] La) (C ⊗[O] Module.Dual O L),
      P.ρ = ρ ∧ P.e = e ∧ (∀ i, P.t i = 1 ⊗ₜ u i) ∧
      P.om = LinearMap.range (TensorProduct.mk O C (Module.Dual O L) 1) ∧
      P.ρΩ = omAct C c ρL ∧ ∀ x, P.ht (1 ⊗ₜ x) = 1 ⊗ₜ D (gen x) := by sorry
