-- Prove2me | Theorems.hex_5c.hex_eb.Thm_GlobalTheory_GeoTie_norm_sum_le_of_le
-- name    : GlobalTheory.GeoTie.norm_sum_le_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:18:42.937665+00:00
-- url     : https://prove2.me/theorems/5ceb54ae-fa2e-5bc0-a8c3-b6ec1ce7e65d
-- title:
--   Geo Tie: norm sum le of le
-- statement:
--   The Geo Tie construction uses the norm sum le of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSumLeOfLe.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormSumLeOfLe.lean#L25-L33

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_c0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormEqOfMemClosure
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_6d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBallStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulMemSupLatticeOfMemLocalUnitBallStatement
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExistsStatement
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisRationalFormsLocalUnitBallStatement
import Definitions.hex_00.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitBallFiniteUnramifiedDescentComplexPadicStatement
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteUnramifiedApproximationPadicStatement
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbeddingStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisTer
import Definitions.hex_3c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
import Theorems.hex_76.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_norm_sum_le_of_le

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.GeoTie.norm_sum_le_of_le {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (g : ι → ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ s, ‖g k‖ ≤ r) : ‖∑ k ∈ s, g k‖ ≤ r := by sorry
