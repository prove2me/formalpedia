-- Prove2me | Theorems.hex_8f.hex_23.Thm_GlobalTheory_TopVanish_vanish_of_model
-- name    : GlobalTheory.TopVanish.vanish_of_model
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:58.319239+00:00
-- url     : https://prove2.me/theorems/8f23bc1a-b0db-5c78-80d3-13fb41b7bf33
-- title:
--   Top Vanish: vanish of model
-- statement:
--   The Top Vanish construction uses the vanish of model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L135-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L135-L189

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish

theorem GlobalTheory.TopVanish.vanish_of_model (hT : Formalism.GaloisCohomology.LocalTateDualityK) {l : ℕ} [Fact l.Prime] (K : FinExt l) {O M k : Type}
    [CommRing O] [AddCommGroup M] [Module O M] [Field k] [Finite k] [CharP k l]
    (π : Representation O ↥(GK K) M) (hlc : ∀ m, IsLocallyConstant fun g => π g m) (A : Ob k ↥(GK K))
    (E : M ≃+ (Fin A.m → k)) (hE : ∀ g m, E (π g m) = A.ρ g (E m)) (ω : ↥(GK K) →* kˣ)
    (hω : ∀ g, (ω g : k) = ((Formalism.GaloisCohomology.cycK l K.1 1 (K.1.fixingSubgroupEquiv g) : ZMod (l ^ 1)).val : k))
    (h : ∀ e : ℤ, -1 ≤ e → e < 1 → ∀ (A₁ : Ob k ↥(GK K)) (j : (Fin A₁.m → k) →ₗ[k] (Fin A.m → k))
      (p : (Fin A₁.m → k) →ₗ[k] (Fin 1 → k)), IsHom A₁ A j → Function.Injective j →
      IsHom A₁ (chr (ω ^ (-e))) p → p = 0) :
    π.invariants = ⊥ ∧ Subsingleton (ReciprocityTheory.Def.H2 π ⊤) := by sorry
