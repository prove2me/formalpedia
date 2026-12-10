-- Prove2me | Theorems.hex_a7.hex_b0.Thm_GlobalTheory_T_uniformization_linear_equiv_unique
-- name    : GlobalTheory.T.uniformization_linear_equiv_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T05:28:46.839745+00:00
-- url     : https://prove2.me/theorems/a7b0c9b2-fbe1-5432-8ae9-673c8f640a20
-- title:
--   T: uniformization linear equiv unique
-- statement:
--   The T construction uses the uniformization linear equiv unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizationLinearEquivUniqueStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformizationLinearEquivUniqueStatement.lean#L15-L16

import Mathlib
import Definitions.hex_26.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationLinearEquivUnique
import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizationLinearEquivUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.uniformization_linear_equiv_unique : ∀ (R : Type) [CommRing R] (f : R →+* ℂ) (P₀ : Out.PolAV (Sp R)) (Q Q' : Out.PolAV (Sp ℂ)) (ψ : Q.A.left ⟶ P₀.A.left) (ψ' : Q'.A.left ⟶ P₀.A.left) (g : ℕ) (u : HolUnif Q.A Q.L g) (u' : HolUnif Q'.A Q'.L g) (Hm Hm' : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (χ' : u'.Λ → ℂ), Q.g = g → Q'.g = g → GlobalTheory.IsPolFibre f P₀ Q ψ → GlobalTheory.IsPolFibre f P₀ Q' ψ' → u.IsAH Hm χ → u'.IsAH Hm' χ' → ∃ F : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ z, F z ∈ u'.Λ ↔ z ∈ u.Λ) ∧ ∀ z w, hermForm Hm' (F z) (F w) = hermForm Hm z w := by sorry
