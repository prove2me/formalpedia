-- Prove2me | Theorems.hex_54.hex_b1.Thm_GlobalTheory_FiniteAdm_finite_classes_subset_admissible_of_goodO
-- name    : GlobalTheory.FiniteAdm.finite_classes_subset_admissible_of_goodO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:22.588148+00:00
-- url     : https://prove2.me/theorems/54b1cb08-1f46-5934-9e97-b64b0c61a216
-- title:
--   Finite Adm: finite classes subset admissible of good O
-- statement:
--   The Finite Adm construction uses the finite classes subset admissible of good O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L481-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L481-L492

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1)
open scoped Pointwise
open GlobalTheory GlobalTheory.FiniteAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ}
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)} [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
omit [IsTopologicalRing LL] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]

theorem GlobalTheory.FiniteAdm.finite_classes_subset_admissible_of_goodO [TopologicalSpace Qp] (hO : Formalism.MainNotions.N.GoodO (Qp := Qp) LL O)
    (hfin : ∀ c : O, c ≠ 0 → Finite (O ⧸ Ideal.span {c}))
    (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Irreducible Γ.lam) {r : ℕ} (D : TopData n r) (hD : IsTopGal PD emb D Γ)
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (X : Type) [AddCommGroup X] [Module O X] [Finite X]
    (hA : ∃ A : Submodule O (H1 (twCoef Γ.W₀ Γ.χ₁ X) ⊤), adm PD emb Γ D.t D.Ut Γ.W₀ X = A)
    (hmap : ∀ (Y : Type) [AddCommGroup Y] [Module O Y] [Finite Y] (f : Y →ₗ[O] X)
      (c : H1 (twCoef Γ.W₀ Γ.χ₁ Y) ⊤), c ∈ adm PD emb Γ D.t D.Ut Γ.W₀ Y →
        coefH1 Γ.W₀ Γ.χ₁ f c ∈ adm PD emb Γ D.t D.Ut Γ.W₀ X) :
    (finiteSelmer PD Γ.T₀.L Γ.χ₁ X : Set _) ⊆ adm PD emb Γ D.t D.Ut Γ.W₀ X := by sorry
