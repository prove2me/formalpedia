-- Prove2me | Theorems.hex_63.hex_c7.Thm_GlobalTheory_FiniteAdm_cyclic_mem_adm
-- name    : GlobalTheory.FiniteAdm.cyclic_mem_adm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:17:13.834129+00:00
-- url     : https://prove2.me/theorems/63c7e254-5a9f-5c28-a6a2-3acb079bfa38
-- title:
--   Finite Adm: cyclic mem adm
-- statement:
--   The Finite Adm construction uses the cyclic mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L399-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L399-L437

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

theorem GlobalTheory.FiniteAdm.cyclic_mem_adm (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Irreducible Γ.lam) {r : ℕ} (D : TopData n r) (hD : IsTopGal PD emb D Γ)
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1)) (z : ↥(latticeCocycles (twLattice Γ.T₀.L Γ.χ₁⁻¹)))
    (hz : (z : G → Γ.T₀.V) ∈ finiteCocycles PD (twistRep Γ.T₀.ρ (chiLL LL Γ.χ₁⁻¹))) {a : ℕ} (ha : 1 ≤ a)
    [Finite (O ⧸ Ideal.span {Γ.lam ^ a})]
    (hm : tensCoc Γ.T₀.L Γ.χ₁ (O ⧸ Ideal.span {Γ.lam ^ a}) z 1 ∈
      Z1 (twCoef Γ.W₀ Γ.χ₁ (O ⧸ Ideal.span {Γ.lam ^ a})) ⊤) :
    Submodule.Quotient.mk ⟨_, hm⟩ ∈ adm PD emb Γ D.t D.Ut Γ.W₀ (O ⧸ Ideal.span {Γ.lam ^ a}) := by sorry
