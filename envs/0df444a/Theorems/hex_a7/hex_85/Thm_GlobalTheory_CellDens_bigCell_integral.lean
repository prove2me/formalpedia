-- Prove2me | Theorems.hex_a7.hex_85.Thm_GlobalTheory_CellDens_bigCell_integral
-- name    : GlobalTheory.CellDens.bigCell_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:09:55.838905+00:00
-- url     : https://prove2.me/theorems/a7854038-df83-5be5-bb68-6ee28d5d5c4c
-- title:
--   Cell Dens: big Cell integral
-- statement:
--   The Cell Dens construction uses the big Cell integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralBigCellHaarDensityConstant.lean#L303-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralBigCellHaarDensityConstant.lean#L303-L333

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_50.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntriesStatement
import Definitions.hex_ad.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieEntriesUnipotentBesselNCharacterizationStatement
import Definitions.hex_ef.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselBigCellCoordinatesUniqueStatement
import Definitions.hex_c9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExpInjectiveStrictUpperTriangularStatement
import Definitions.hex_0a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSkewAndFrobeniusStatement
import Definitions.hex_7f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellChartDifferentialSurjectiveSkewStatement
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeImageOfSqrtTwoIsometricLinearEquivStatement
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSummaStatement
import Definitions.hex_52.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoBallMeanBigCellWeightStatement
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstant
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens
variable {k r : ℕ}

theorem GlobalTheory.CellDens.bigCell_integral : ∀ (k r : ℕ) (μG μb : Measure (Mt k r)) (c cb : ℝ), 0 < c → 0 < cb → IsHaarOn (GG k r) μG → HasDens (GG k r) μG (ENNReal.ofReal c) → IsHaarOn (Formalism.FourierDecayAlt.B2.UWb k r) μb → HasDens (Formalism.FourierDecayAlt.B2.UWb k r) μb (ENNReal.ofReal cb) → ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μG = ENNReal.ofReal (c / cb * 2 ^ r) * ∫⁻ x : Fin r → ℂ, ENNReal.ofReal (Formalism.FourierDecayAlt.B2.cWeight k r x) * ∫⁻ p : (Mt k r × Mt k r) × Mt k r, f ((Matrix.of p.1.1)⁻¹ * bigCell k r x 1 * Matrix.of p.2 * Matrix.of p.1.2) ∂(((haarLie (Nset k r) 1).prod (haarLie (Nset k r) 1)).prod μb) := by sorry
