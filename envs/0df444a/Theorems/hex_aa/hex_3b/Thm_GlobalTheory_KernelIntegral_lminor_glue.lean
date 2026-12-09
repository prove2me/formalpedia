-- Prove2me | Theorems.hex_aa.hex_3b.Thm_GlobalTheory_KernelIntegral_lminor_glue
-- name    : GlobalTheory.KernelIntegral.lminor_glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:20:42.641144+00:00
-- url     : https://prove2.me/theorems/aa3b1621-d95e-5329-921a-12690e4b1f60
-- title:
--   Kernel Integral: lminor glue
-- statement:
--   The Kernel Integral construction uses the lminor glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L20-L37

import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_0f.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustStatementPfA
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
import Definitions.hex_cd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralFlagDensityFibreBoundedDomain
import Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorFlagDensityGlueLowerUnitriangular
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralPiFibreMeasurePreserving
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinates
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsMixedProj
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralUnitaryKernelLeExpPowEight
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_2d.hex_6d.Thm_GlobalTheory_FieldModel_HasModel_glue
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_GlueTwoLB_glue
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_KS_GlueDer_glue
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_96.Thm_GlobalTheory_RepUniq_NoZero_glue
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_99.hex_94.Thm_GlobalTheory_UU_SymSec_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open Matrix Formalism.DegreeFormula Formalism.MJ GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.KernelIntegral

theorem GlobalTheory.KernelIntegral.lminor_glue {r p q : ℕ} {e : Fin r ≃ Fin p ⊕ Fin q} (he : IsBlockSL2Embedding e) {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : reindex e e A = -Formalism.UG.Jpq p q) (w : (Fin p × Fin q → ℂ) × (Low q → ℂ) × (Low p → ℂ))
    (hw : toMat w.1 ∈ hcDom p q) (i : Fin (r + 1)) (hi : (i : ℕ) = q) :
    lminor ((uni (glue e w))ᴴ * A * uni (glue e w)) i = (hQ (toMat w.1)).det := by sorry
