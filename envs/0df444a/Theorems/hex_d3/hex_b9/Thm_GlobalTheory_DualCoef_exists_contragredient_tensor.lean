-- Prove2me | Theorems.hex_d3.hex_b9.Thm_GlobalTheory_DualCoef_exists_contragredient_tensor
-- name    : GlobalTheory.DualCoef.exists_contragredient_tensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:48:42.538115+00:00
-- url     : https://prove2.me/theorems/d3b9757a-89d9-5b90-9564-54393b7f92be
-- title:
--   Dual Coef: exists contragredient tensor
-- statement:
--   The Dual Coef construction uses the exists contragredient tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoefficientSpaceDualDiscreteSeriesModelPos.lean#L125-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCoefficientSpaceDualDiscreteSeriesModelPos.lean#L125-L165

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_c7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorProductDefiniteUnitaryLocalModelsIrreducib
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_3f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPos
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.DualCoef

theorem GlobalTheory.DualCoef.exists_contragredient_tensor {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] {H : ι → Type}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    (r : ∀ i, G →* Module.End ℂ (H i)) (hu : ∀ i g v, ‖r i g v‖ = ‖v‖) (hc : ∀ i v, Continuous fun g => r i g v)
    (hi : ∀ U : Submodule ℂ (⨂[ℂ] i, H i), (∀ g, ∀ x ∈ U, tensRep r g x ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (ρ : G →* Module.End ℂ (EuclideanSpace ℂ κ))
      (e : EuclideanSpace ℂ κ ≃ₗ[ℂ] Module.Dual ℂ (⨂[ℂ] i, H i)),
      (∀ g w x, e (ρ g w) x = e w (tensRep r g⁻¹ x)) ∧ (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) ∧
      (∀ x, Continuous fun g => ρ g x) ∧
      ∀ U : Submodule ℂ (EuclideanSpace ℂ κ), (∀ g, U.map (ρ g) ≤ U) → U = ⊥ ∨ U = ⊤ := by sorry
