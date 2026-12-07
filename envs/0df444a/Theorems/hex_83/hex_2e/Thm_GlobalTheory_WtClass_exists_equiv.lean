-- Prove2me | Theorems.hex_83.hex_2e.Thm_GlobalTheory_WtClass_exists_equiv
-- name    : GlobalTheory.WtClass.exists_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:24:28.53682+00:00
-- url     : https://prove2.me/theorems/832e63f3-7f81-507e-94a8-acb71c56399a
-- title:
--   Wt Class: exists equiv
-- statement:
--   The Wt Class construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicWeightDominantIsoExists.lean#L259-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AlgebraicWeightDominantIsoExists.lean#L259-L305

import Mathlib
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_23.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicWeightPolyMatrixMultiplicativeStatement
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolynomialRepGLComplexAlgebraicWeightEvalPointStatement
import Definitions.hex_b5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBorelEigenvectorOfPolynomialRepGLComplexStatement
import Definitions.hex_8d.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRationalPointOrbitAlgebraicWeight
import Definitions.hex_54.hex_e3.Def_Formalism_LocalToGlobal_Columns_MtAdWtIrr
import Definitions.hex_f9.hex_7f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixEx
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulVecEqProdSmul
import Definitions.hex_4a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicWeightDominantIsoExists
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WtClass
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

theorem GlobalTheory.WtClass.exists_equiv {Φ : (ι → GL (Fin n) ℂ) → Matrix κ κ ℂ} {Φ' : (ι → GL (Fin n) ℂ) → Matrix κ' κ' ℂ}
    (hmul : ∀ g h, Φ (g * h) = Φ g * Φ h) (hmul' : ∀ g h, Φ' (g * h) = Φ' g * Φ' h)
    (hc : Continuous Φ) (hc' : Continuous Φ')
    (hspan : ∀ x, x ≠ 0 → ∀ w, w ∈ Submodule.span ℂ (Set.range fun g => Φ g *ᵥ x))
    (hspan' : ∀ x, x ≠ 0 → ∀ w, w ∈ Submodule.span ℂ (Set.range fun g => Φ' g *ᵥ x))
    {u v : κ → ℂ} {u' v' : κ' → ℂ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu0' : u' ≠ 0) (hv0' : v' ≠ 0)
    (hu : ∀ l : ι → GL (Fin n) ℂ, (∀ τ, PI.UnitaryGroupMassFormula.HwConjInf.LowUni (l τ).val) → u ᵥ* Φ l = u)
    (hu' : ∀ l : ι → GL (Fin n) ℂ, (∀ τ, PI.UnitaryGroupMassFormula.HwConjInf.LowUni (l τ).val) → u' ᵥ* Φ' l = u')
    (χ : (ι → GL (Fin n) ℂ) → ℂ)
    (hv : ∀ b : ι → GL (Fin n) ℂ, (∀ τ, (b τ).val.BlockTriangular id) → Φ b *ᵥ v = χ b • v)
    (hv' : ∀ b : ι → GL (Fin n) ℂ, (∀ τ, (b τ).val.BlockTriangular id) → Φ' b *ᵥ v' = χ b • v') :
    ∃ e : (κ → ℂ) ≃ₗ[ℂ] (κ' → ℂ), ∀ g x, e (Φ g *ᵥ x) = Φ' g *ᵥ e x := by sorry
