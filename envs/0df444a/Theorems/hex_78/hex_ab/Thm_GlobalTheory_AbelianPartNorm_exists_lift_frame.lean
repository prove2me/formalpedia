-- Prove2me | Theorems.hex_78.hex_ab.Thm_GlobalTheory_AbelianPartNorm_exists_lift_frame
-- name    : GlobalTheory.AbelianPartNorm.exists_lift_frame
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:29:19.065927+00:00
-- url     : https://prove2.me/theorems/78abd193-2a85-52e3-9221-fa964a5e3e67
-- title:
--   Abelian Part Norm: exists lift frame
-- statement:
--   The Abelian Part Norm construction uses the exists lift frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L350-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/AbelianPartSectionNormSqEqThetaData.lean#L350-L421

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

theorem GlobalTheory.AbelianPartNorm.exists_lift_frame (D₀ : Out.DegPre ℂ) {n g : ℕ} (u : HolUnif D₀.P.A D₀.P.L n) {Hm : Matrix (Fin n) (Fin n) ℂ}
    {χ : u.Λ → ℂ} (hAH : u.IsAH Hm χ) (hrig : u.IsRig D₀.rig) {th : D₀.P.L.Sec} {θ : (Fin n → ℂ) → ℂ}
    (hθ : u.IsFn th θ) (G : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ D₀.P.A)) (hadd : ∀ z w, G (z + w) = G z * G w)
    (hhol : IsHolTo Set.univ fun z => (G z).left) (hon : Function.Surjective G) {ψ : (Fin g → ℂ) → ℂ}
    (hψ : IsFnInRigFrame D₀ (fun z => (G z).left) th ψ) :
    ∃ (F : (Fin g → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (ρ : (Fin g → ℂ) → ℂ), Function.Surjective F ∧
      (∀ z, G z = 1 → F z ∈ u.Λ) ∧ (∀ z, (∀ s : ℂ, G (s • z) = 1) → F z = 0) ∧
      Differentiable ℂ ρ ∧ (∀ z, ρ z ≠ 0) ∧ ρ 0 = 1 ∧ ∀ z, ψ z = θ (F z) * ρ z := by sorry
