-- Prove2me | Theorems.hex_cc.hex_f3.Thm_GlobalTheory_TopVanish_vanish_of_lattice
-- name    : GlobalTheory.TopVanish.vanish_of_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:02:59.201785+00:00
-- url     : https://prove2.me/theorems/ccf3f713-d198-5bb6-afb4-616d360032e1
-- title:
--   Top Vanish: vanish of lattice
-- statement:
--   The Top Vanish construction uses the vanish of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L191-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/VanishOfLattice.lean#L191-L216

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.TopVanish.vanish_of_lattice (hT : Formalism.GaloisCohomology.LocalTateDualityK) {l : ℕ} [Fact l.Prime] (K : FinExt l) {LL O k : Type}
    [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL] [Field k] [Finite k]
    [CharP k l] [Algebra O k] (hO : GoodO (Qp := ℚ_[l]) LL O) (Γ : GalData ↥(GK K) ℚ_[l] LL O) (hlam : Γ.lam ≠ 0)
    (hχ : Continuous fun g => algebraMap O LL (Γ.χ₁ g)) (A : Ob k ↥(GK K))
    (q : ↥Γ.T₀.L.T →ₗ[O] (Fin A.m → k)) (hq : Function.Surjective q) (hk : KerIs Γ.lam q)
    (hqρ : ∀ σ x, q (twistRep Γ.W₀ Γ.χ₁⁻¹ σ x) = A.ρ σ (q x)) (ω : ↥(GK K) →* kˣ)
    (hω : ∀ g, (ω g : k) = ((Formalism.GaloisCohomology.cycK l K.1 1 (K.1.fixingSubgroupEquiv g) : ZMod (l ^ 1)).val : k))
    (h : ∀ e : ℤ, -1 ≤ e → e < 1 → ∀ (A₁ : Ob k ↥(GK K)) (j : (Fin A₁.m → k) →ₗ[k] (Fin A.m → k))
      (p : (Fin A₁.m → k) →ₗ[k] (Fin 1 → k)), IsHom A₁ A j → Function.Injective j →
      IsHom A₁ (chr (ω ^ (-e))) p → p = 0) :
    (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ).invariants = ⊥ ∧ Subsingleton (ReciprocityTheory.Def.H2 (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ) ⊤) := by sorry
