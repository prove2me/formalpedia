-- Prove2me | Theorems.hex_d6.hex_b0.Thm_GlobalTheory_AbelianPartNorm_mean_eq
-- name    : GlobalTheory.AbelianPartNorm.mean_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:29:15.008227+00:00
-- url     : https://prove2.me/theorems/d6b023ae-a030-5055-b291-0ade4862c856
-- title:
--   Abelian Part Norm: mean eq
-- statement:
--   The Abelian Part Norm construction uses the mean eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L287-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L287-L348

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm

theorem GlobalTheory.AbelianPartNorm.mean_eq {n g : ℕ} {τ : Matrix (Fin n) (Fin n) ℂ} {c₁ c₂ : Fin n → ℂ} (hs : τ.IsSymm)
    (hp : (τ.map Complex.im).PosDef) (h₁ : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2) (h₂ : ∀ i, c₂ i = 0 ∨ c₂ i = 1 / 2)
    {κ : ℂ} (hκ : κ ≠ 0) {Λ : Submodule ℤ (Fin g → ℂ)} [DiscreteTopology Λ] {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hH : Hm.IsHermitian) (hint : ∀ a b : Λ, ∃ k : ℤ, (k : ℝ) = (hermForm Hm a b).im)
    {χ : Λ → ℂ} (hχ : ∀ l, ‖χ l‖ = 1) {θ : (Fin g → ℂ) → ℂ}
    (hθ : ∀ (l : Λ) z, θ (z + l) = χ l * Complex.exp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) * θ z)
    (F : (Fin n → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hFs : Function.Surjective F)
    (hF : ∀ a b : Fin n → ℤ, F ((fun i => (a i : ℂ)) + τ *ᵥ (fun i => (b i : ℂ))) ∈ Λ)
    {ρ : (Fin n → ℂ) → ℂ} (hρ : Differentiable ℂ ρ) (hρn : ∀ x, ρ x ≠ 0) (hρ0 : ρ 0 = 1)
    (e : ∀ x, κ * thetaChar τ c₁ c₂ x = θ (F x) * ρ x) {Fd : Set (Fin g → ℂ)}
    (hFd : IsAddFundamentalDomain Λ Fd volume) :
    (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) / (volume Fd).toReal =
      ‖κ‖ ^ 2 * (Real.sqrt (2 ^ n * (τ.map Complex.im).det))⁻¹ := by sorry
