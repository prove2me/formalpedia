-- Prove2me | Theorems.hex_b1.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_QuotLoc_limit_core
-- name    : GlobalTheory.CompanionTheory.Ar.QuotLoc.limit_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:47:47.137128+00:00
-- url     : https://prove2.me/theorems/b1771d24-6b2d-5e5e-88ec-0e67218785cd
-- title:
--   Quot Loc: limit core
-- statement:
--   The Quot Loc construction uses the limit core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExpLogCoverBound.lean#L133-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FamilyExpLogCoverBound.lean#L133-L242

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_2e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodSetClosedStatement
import Definitions.hex_15.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodHolomorphicContinuationStatement
import Definitions.hex_0c.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionSectionEqOfConnectedStatement
import Definitions.hex_e5.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodLatticeDiscreteFreeStatement
import Definitions.hex_38.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpLogCoverBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.QuotLoc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat Metric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.QuotLoc.limit_core {R : Type} [CommRing R] (t : SAB H (Sp R)) {g n : ℕ} {M : LieModel t.G (𝟙 (Sp R)) (Fin g → R)}
    {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (e : FamExp t.G M B ψ) (hhol : IsHolPts B ψ)
    {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B) {bs : ℕ → Fin n → ℂ} (hbs : Tendsto bs atTop (𝓝 b₀))
    {Λ : Type} [AddCommGroup Λ] (Ef : Λ → Λ → ℤ) (P : ℕ → Λ →+ (Fin g → ℂ))
    (hlink : ∀ m, (∀ p, p ∈ e.per (bs m) ↔ ∃ x, P m x = p) ∧ ∀ (N : ℕ) (ζ : ℂˣ) (x x' : Λ), 0 < N →
      GlobalTheory.UU.CubWeil t.cub N (e.ex (bs m) ((N : ℂ)⁻¹ • P m x)) (e.ex (bs m) ((N : ℂ)⁻¹ • P m x')) (unitOn ζ) →
      (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((Ef x x' : ℤ) : ℂ) / N))
    (W : Submodule ℤ Λ) (per : W →+ (Fin g → ℂ))
    (hper : ∀ x : W, Tendsto (fun m => P m x) atTop (𝓝 (per x)))
    (h4 : ∀ (x : ℕ → Λ) (p : Fin g → ℂ), Tendsto (fun m => P m (x m)) atTop (𝓝 p) →
      ∃ x₀ : W, p = per x₀ ∧ ∀ᶠ m in atTop, x m = x₀) :
    (∀ x : W, per x ∈ e.per b₀) ∧ (∀ p ∈ e.per b₀, ∃ x : W, per x = p) ∧
      ∀ (N : ℕ) (ζ : ℂˣ) (x x' : W), 0 < N →
        (ζ : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * ((Ef x x' : ℤ) : ℂ) / N) →
        GlobalTheory.UU.CubWeil t.cub N (e.ex b₀ ((N : ℂ)⁻¹ • per x)) (e.ex b₀ ((N : ℂ)⁻¹ • per x')) (unitOn ζ) := by sorry
