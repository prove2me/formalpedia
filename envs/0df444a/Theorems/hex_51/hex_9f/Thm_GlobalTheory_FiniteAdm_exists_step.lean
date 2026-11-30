-- Prove2me | Theorems.hex_51.hex_9f.Thm_GlobalTheory_FiniteAdm_exists_step
-- name    : GlobalTheory.FiniteAdm.exists_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:26:13.336315+00:00
-- url     : https://prove2.me/theorems/519fdee6-ace6-48ea-be2d-1e722dea4e04
-- title:
--   Finite Adm: exists step
-- statement:
--   The Finite Adm construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L299-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L299-L329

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
    {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]

theorem GlobalTheory.FiniteAdm.exists_step (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb) (htw : TwistCrys PD O emb)
    (Γ : GalData G Qp LL O) (hlam : Γ.lam ≠ 0) {U : ZMod n → Multiset ℤ} {w : ZMod n → ℤ} {s : ℕ}
    (T : LocLat G Qp LL O) (hT : CrysWith PD emb T.ρ (fun i => U i + block (w i) s))
    (hss : SameSS (modRep (latRep T.L) Γ.lam) (Γ.refRep s)) {χ : G →* Oˣ} (hχs : χ = Γ.chi (s + 1))
    (hχ : IsCrysChar PD emb χ (fun i => w i + s)) (z : ↥(latticeCocycles (twLattice T.L χ⁻¹)))
    (hz : (z : G → T.V) ∈ finiteCocycles PD (twistRep T.ρ (chiLL LL χ⁻¹))) :
    ∃ T' : LocLat G Qp LL O, CrysWith PD emb T'.ρ (fun i => U i + block (w i) (s + 1 : ℕ)) ∧
      SameSS (modRep (latRep T'.L) Γ.lam) (Γ.refRep (s + 1)) ∧
      ∃ e : ↥T'.L.T ≃ₗ[O] (↥T.L.T × O), ∀ g x, e (latRep T'.L g x) =
        (latRep T.L g (e x).1 + ((χ g : O) * (e x).2) • (evT (twLattice T.L χ⁻¹) g z : ↥T.L.T),
          (χ g : O) * (e x).2) := by sorry
