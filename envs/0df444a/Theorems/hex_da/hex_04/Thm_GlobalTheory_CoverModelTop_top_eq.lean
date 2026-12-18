-- Prove2me | Theorems.hex_da.hex_04.Thm_GlobalTheory_CoverModelTop_top_eq
-- name    : GlobalTheory.CoverModelTop.top_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T06:44:29.883717+00:00
-- url     : https://prove2.me/theorems/da0423ed-8c43-520c-a62b-1d9e9ef280d2
-- title:
--   Cover Model Top: top eq
-- statement:
--   The Cover Model Top construction uses the top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLineBundleInducedArith.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicLineBundleInducedArith.lean#L17-L35

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_68.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombEquiv
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.ArInt GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ProjVar
open GlobalTheory GlobalTheory.CoverModelTop

theorem GlobalTheory.CoverModelTop.top_eq : GlobalTheory.Published.ArCalc → GlobalTheory.Published.ArDegree → ∀ {F : Type} [Field F] [NumberField F] {C : GlobalTheory.TrueGeo.CxSt F} (Y : GlobalTheory.ProjVar.Var F) {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (A : ι → GlobalTheory.TrueGeo.Adl C Y), (∀ i, (A i).n = 1) → ∀ (M : GlobalTheory.TrueGeo.Model Y) (L : ι → GlobalTheory.HermLB M.p) (m : ℕ+) (Ψ : MvPolynomial ι ℝ →ₗ[ℝ] ℝ), (∀ i, (A i).Induced M (L i) m 0) → (haveI := M.ar.isIntegral; IsArFun L Y.dim Ψ) → ∀ (V : GlobalTheory.Mean4O.Cover Y) (L' : κ → GlobalTheory.HermLB V.p) (Φ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ), (∀ z, V.Induces (A (e z)) (L' z) 1) → IsArFun L' Y.dim Φ → ∀ n : ι → ℤ, Ψ (lin (fun i => (n i : ℝ)) ^ (Y.dim + 1)) / (((m : ℕ) : ℝ) ^ (Y.dim + 1) * (Module.finrank ℚ F : ℝ)) = Φ (lin (fun z => (n (e z) : ℝ)) ^ (Y.dim + 1)) / V.ν := by sorry
