-- Prove2me | Theorems.hex_a0.hex_57.Thm_GlobalTheory_FiniteAdm_exists_ext
-- name    : GlobalTheory.FiniteAdm.exists_ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:49:49.708341+00:00
-- url     : https://prove2.me/theorems/a057e2ac-d3ca-4c12-9ed2-24826e44843e
-- title:
--   Finite Adm: exists ext
-- statement:
--   The Finite Adm construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L215-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteClassesSubsetAdmissibleOfGoodO.lean#L215-L246

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_77.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthOfSmulEqZero
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.FiniteAdm.exists_ext (hinj : Function.Injective (algebraMap O LL)) (hext : GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions.ExtCrysAt PD emb)
    (htw : TwistCrys PD O emb) (T : LocLat G Qp LL O) {U : ZMod n → Multiset ℤ} (hT : CrysWith PD emb T.ρ U)
    {χ : G →* Oˣ} {a : ZMod n → ℤ} (hχ : IsCrysChar PD emb χ a) (z : ↥(latticeCocycles (twLattice T.L χ⁻¹)))
    (hz : (z : G → T.V) ∈ finiteCocycles PD (twistRep T.ρ (chiLL LL χ⁻¹))) :
    ∃ T' : LocLat G Qp LL O, CrysWith PD emb T'.ρ (fun i => U i + {a i}) ∧
      ∃ e : ↥T'.L.T ≃ₗ[O] (↥T.L.T × O), ∀ g x, e (latRep T'.L g x) =
        (latRep T.L g (e x).1 + ((χ g : O) * (e x).2) • (evT (twLattice T.L χ⁻¹) g z : ↥T.L.T),
          (χ g : O) * (e x).2) := by sorry
