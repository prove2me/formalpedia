-- Prove2me | Theorems.hex_d6.hex_8d.Thm_GlobalTheory_KernelIntegral_lintegral_kaF_le
-- name    : GlobalTheory.KernelIntegral.lintegral_kaF_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:14:05.944253+00:00
-- url     : https://prove2.me/theorems/d68ddfe5-0420-5e35-8a25-6eae0f63d557
-- title:
--   Kernel Integral: lintegral ka F le
-- statement:
--   The Kernel Integral construction uses the lintegral ka F le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L279-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralUnitaryKernelLeExpPowEight.lean#L279-L301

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
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.KernelIntegral.lintegral_kaF_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (y : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), 0 < X.p0 → X.p0 < r →
    ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X y →
    ∫⁻ z, ENNReal.ofReal (ReciprocityTheory.ChartRestriction.G.AR.Up.kaF X y (4 * (X.Ψ.card : ℝ) * (r : ℝ) ^ 2 + 1) z)
      ∂(ReciprocityTheory.ChartRestriction.G.AR.Up.muF X y) ≤ ENNReal.ofReal (Real.exp (C * ((X.Ψ.card : ℝ) * r) ^ 8)) := by sorry
