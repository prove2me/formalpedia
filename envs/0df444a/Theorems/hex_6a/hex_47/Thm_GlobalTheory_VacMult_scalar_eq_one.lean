-- Prove2me | Theorems.hex_6a.hex_47.Thm_GlobalTheory_VacMult_scalar_eq_one
-- name    : GlobalTheory.VacMult.scalar_eq_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:06:59.971183+00:00
-- url     : https://prove2.me/theorems/6a47545a-3461-5685-ab36-ee1d2c6b05c1
-- title:
--   Vac Mult: scalar eq one
-- statement:
--   The Vac Mult construction uses the scalar eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/VacuumMultiplierTrivialPrincipalCongruence.lean#L41-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/VacuumMultiplierTrivialPrincipalCongruence.lean#L41-L97

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_75.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuumStatement
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_65.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleIndicatorFunctions
import Definitions.hex_50.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeDatumOfSelfDualLattice
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_d4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmUnitPowFourIdempotentModEight
import Definitions.hex_df.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaSqTransformLevelEight
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RatioSqEqDetJAut
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_a4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumMultiplierTrivialPrincipalCongruence
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VacMult
open Complex Matrix NumberField
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.VacMult.scalar_eq_one {g n : ℕ} (hn : Even n) (σ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hσ : σ ∈ Matrix.symplecticGroup (Fin g) ℤ)
    (h8 : ∀ i j, (8 : ℤ) ∣ σ (Sum.inl i) (Sum.inr j) ∧ (8 : ℤ) ∣ σ (Sum.inr i) (Sum.inl j))
    (hdet : (8 : ℤ) ∣ σ.toBlocks₂₂.det - 1) (c₁ c₂ : Fin g → ℂ) (h₁ : ∀ k, c₁ k = 0 ∨ c₁ k = 1 / 2)
    (h₂ : ∀ k, c₂ k = 0 ∨ c₂ k = 1 / 2) (τ τ' h h' Q Q' : Matrix (Fin g) (Fin g) ℂ)
    (hτ : τ ∈ SiegelH (Fin g)) (hu : IsUnit h.det) (e₁ : τ' = spAct σ τ)
    (e₂ : h' = ((jAut σ τ)⁻¹)ᵀ * h) (e₃ : h.det = (jAut σ τ).det * h'.det) (C a : ℂ) (hC : C ≠ 0)
    (hz : ∀ z : Fin n → Fin g → ℂ,
      C * h.det ^ (n / 2) * ∏ k, (cexp (Real.pi / 2 * ((h *ᵥ z k) ⬝ᵥ Q *ᵥ (h *ᵥ z k))) *
        thetaChar τ c₁ c₂ (h *ᵥ z k)) =
      a * (C * h'.det ^ (n / 2) * ∏ k, (cexp (Real.pi / 2 * ((h' *ᵥ z k) ⬝ᵥ Q' *ᵥ (h' *ᵥ z k))) *
        thetaChar τ' c₁ c₂ (h' *ᵥ z k)))) : a = 1 := by sorry
