-- Prove2me | Theorems.hex_a9.hex_09.Thm_RootFieldNumerics_Ref_exists_res_degree
-- name    : RootFieldNumerics.Ref.exists_res_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:28:58.257222+00:00
-- url     : https://prove2.me/theorems/a90935e9-6616-5b4b-a469-4600b340188d
-- title:
--   Ref: exists res degree
-- statement:
--   The Ref construction uses the exists res degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsResDegree.lean#L36-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsResDegree.lean#L36-L247

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_ec.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphicStatement
import Definitions.hex_24.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_BirationalOfClosure
import Definitions.hex_56.hex_b7.Def_Development_WeilBound_CoreStatements_FlagImmersions_InteriorUnionEmpty
import Definitions.hex_15.hex_4a.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsResDegree
import Theorems.hex_cc.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_lift_a77fb64b07a2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Ref
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open ReciprocityTheory.AnForm.M
open GlobalTheory.CompanionTheory.Ar.Chg GlobalTheory.CompanionTheory.Ar.Chg.DegBlock GroundTheory.Heights₂.Heights

theorem RootFieldNumerics.Ref.exists_res_degree (hRes : ResExistsStatement) {K₀ K : Type} [Fintype K₀] [Fintype K] {ι₀ : K₀ → Type}
    {ι : K → Type} [∀ k, Fintype (ι₀ k)] [∀ k, Fintype (ι k)] {Ω Ωf : Type} [Field Ω] [Field Ωf] [CharZero Ω]
    (y₀ : (Σ k, ι₀ k) → Ω) (y : (Σ k, ι k) → Ω) {κ : K₀ → K} {v : (Σ k, ι₀ k) → Σ k, ι k} (hv : IsBlockMap κ v)
    (hy : ∀ p, y (v p) = y₀ p) {D : ℕ} (hA₀ : IsArithVar (mCoordIdeal y₀) (D + 1))
    (hA : IsArithVar (mCoordIdeal y) (D + 1)) (hB₀ : Birational y₀) (hB : Birational y)
    {J₀ : Ideal (MRing ι₀)} (hJ : J₀ = ⊤) (R₀ : AnLogRes (mCoordIdeal y₀) J₀ D)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (π : R₀.X → X)
    (hπ : HoloMap R₀.A A π) {d : ℕ} (hd : 0 < d) {br : Set X} (hdeg : IsDegreeOff A R₀.A π d br)
    {n : ℕ} (yf : Fin (n + 1) → Ωf)
    (hgen : Subfield.closure (Set.range fun ij : Fin (n + 1) × Fin (n + 1) => yf ij.1 / yf ij.2) = ⊤)
    (g : Ωf →+* Ω) (hfin : letI := g.toAlgebra; 0 < Module.finrank Ωf Ω)
    (k₀ : K₀) (ix : Fin (n + 1) ≃ ι₀ k₀) (hyf : ∀ j, y₀ ⟨k₀, ix j⟩ = g (yf j))
    (pt : X → Fin (n + 1) → ℂ)
    (hpt : ∀ x, ∃ a : ℂ, (fun j => R₀.lift x x ⟨k₀, ix j⟩) = a • pt (π x))
    (hloc : ∀ x : X, ∃ (U : Set X) (lam : X → Fin (n + 1) → ℂ), IsOpen U ∧ x ∈ U ∧
      (∀ j, A.HoloOn U fun y => lam y j) ∧ ∀ y ∈ U, ∃ a₀ : ℂ, a₀ ≠ 0 ∧ lam y = a₀ • pt y) :
    ∃ (J : Ideal (MRing ι)) (R : AnLogRes (mCoordIdeal y) J D) (h : R.X → R₀.X) (br' : Set X),
      HoloMap R.A R₀.A h ∧ (∀ x, SameOrbit (R₀.lift (h x) (h x)) (fun p => R.lift x x (v p))) ∧
      HoloMap R.A A (π ∘ h) ∧ IsDegreeOff A R.A (π ∘ h) d br' := by sorry
