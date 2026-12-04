-- Prove2me | Theorems.hex_59.hex_9e.Thm_P2M_LevelTowerAlt_Comparison__anCore_45844411c51f
-- name    : P2M_LevelTowerAlt_Comparison__anCore_45844411c51f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:45:55.12015+00:00
-- url     : https://prove2.me/theorems/599e0279-45d5-5459-9cdc-d4b3e692f8d9
-- title:
--   P2 M Level Tower Alt Comparison  an Core 45844411c51f: P2 M Level Tower Alt Comparison  an Core 45844411c51f
-- statement:
--   The P2 M Level Tower Alt Comparison  an Core 45844411c51f construction uses the P2 M Level Tower Alt Comparison  an Core 45844411c51f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L69-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L69-L280

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_99.hex_11.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoEpsT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial (rename)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__anCore_45844411c51f (hR : Replace) (hB : BaseSide) (hI : PB.Inputs) (hK : ResK.ResKStatement) {II : IntersectionSystem}
    (hII : IsFullIntersectionSystem II) {K₁ : Type} [Fintype K₁] {J₁ : K₁ → Type} [∀ k, Fintype (J₁ k)] {P₁ : Ideal (MRing J₁)}
    {d : ℕ} {σ : Type} [Fintype σ] [Nonempty σ] {S : PB.AnSys d σ} (Re : PB.Realis S P₁) (alg : AlgOver Re) (m : σ → ℤ)
    (Sg : HermLine J₁) (hSa : Sg.a = (Top.combLine Re.ref m).a)
    (hSh : ∀ x, Re.π x ∉ bdry S.s → Real.log (Sg.h (Re.R.lift x x)) =
      ∑ a, (m a : ℝ) * (Real.log ((Re.ref a).h (Re.R.lift x x)) + S.ph a (Re.π x)))
    {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
    {D : ComponentData II Ψ K J Ω W} (Hd : HodgeData D) {M : XModel D} (Sr : LogLogRegularisationSetting M D.Xo (muLine Hd)) (B : ℕ)
    (hSr : Sr.IsTied) {K₃ : Type} [Fintype K₃] {ρ : K₃ → Type} [∀ k, Fintype (ρ k)] {κ₁ : K₁ → K₃}
    {v₁ : (Σ k, J₁ k) → Σ k, ρ k} {κ₂ : K → K₃} {v₂ : (Σ k, J k) → Σ k, ρ k} {Ω₃ : Type} [Field Ω₃] [CharZero Ω₃]
    {y : (Σ k, ρ k) → Ω₃} {β : MRing ρ} {b : K₃ → ℕ} (hb₁ : IsBlockMap κ₁ v₁) (hb₂ : IsBlockMap κ₂ v₂)
    (he₁ : mCoordIdeal (y ∘ v₁) = P₁) (he₂ : mCoordIdeal (y ∘ v₂) = mCoordIdeal D.y) (har : IsArithVar (mCoordIdeal y) (d + 1))
    (hβ : IsMultiHomog β b) (hβn : β ∉ mCoordIdeal y)
    (hbd₂ : ∀ z ∈ mcPts (mCoordIdeal y), evC z β ≠ 0 → (fun p => z (v₂ p)) ∉ D.Bd)
    (hiso : ∀ L L' : HermLine ρ, IsPullHerm κ₁ v₁ Sg L → IsPullHerm κ₂ v₂ (muVert Hd B) L' →
      IsoLineOn (mCoordIdeal y) {z | z ∈ mcPts (mCoordIdeal y) ∧ evC z β ≠ 0} L L') :
    ∃ (K' : Type) (_ : Fintype K') (ρ' : K' → Type) (_ : ∀ k, Fintype (ρ' k)) (κ : K₃ → K') (v : (Σ k, ρ k) → Σ k, ρ' k)
      (y' : (Σ k, ρ' k) → Ω₃), IsBlockMap κ v ∧ y' ∘ v = y ∧ blockFnField y' = blockFnField y ∧
      IsArithVar (mCoordIdeal y') (d + 1) ∧ ∀ (Mt : ℝ → HermLine ρ') (l : ℝ → σ → HermLine ρ'),
      (∀ t, IsPullHerm (κ ∘ κ₂) (v ∘ v₂) (muReg Hd Sr B t) (Mt t)) →
      (∀ t a, IsPullHerm (κ ∘ κ₁) (v ∘ v₁) (Re.line a t) (l t a)) → ∀ (a b : ℕ) (n : Fin b → Option σ → ℤ), a + b = d + 1 →
      Tendsto (fun t => II K' ρ' (mCoordIdeal y') (a + b) (Fin.append (fun _ : Fin a => Mt t)
          fun j => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) (n j)) -
        II K' ρ' (mCoordIdeal y') (a + b) (Fin.append
          (fun _ : Fin a => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) fun o => o.elim 0 m)
          fun j => Top.combLine (fun o : Option σ => o.elim (SheetDecomposition.PF.cst ρ') (l t)) (n j))) (𝓝[>] 0) (𝓝 0) := by sorry

alias «LevelTowerAlt».«Comparison₂».«anCore» := P2M_LevelTowerAlt_Comparison__anCore_45844411c51f
