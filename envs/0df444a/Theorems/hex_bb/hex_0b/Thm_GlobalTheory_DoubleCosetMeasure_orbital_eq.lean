-- Prove2me | Theorems.hex_bb.hex_0b.Thm_GlobalTheory_DoubleCosetMeasure_orbital_eq
-- name    : GlobalTheory.DoubleCosetMeasure.orbital_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:09.773135+00:00
-- url     : https://prove2.me/theorems/bb0b9772-803b-59ed-96db-f6d6e1c140b5
-- title:
--   Double Coset Measure: orbital eq
-- statement:
--   The Double Coset Measure construction uses the orbital eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselDoubleCosetMeasureBigCellEq.lean#L42-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselDoubleCosetMeasureBigCellEq.lean#L42-L69

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_e2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsHaarOnIffGroupsUnitaryUnipotent
import Definitions.hex_88.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieIsHaarOnUnipotentRadicalStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBigCellHaarDensityConstantStatement
import Definitions.hex_7d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankOneUnitaryIntegrationFormulaExactConstantStatement
import Definitions.hex_64.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselDoubleCosetMeasureBigCellEq
import Theorems.hex_bc.hex_b9.Thm_Formalism_FourierDecayAlt_P_B2x1_invM_meas
import Theorems.hex_8f.hex_11.Thm_Formalism_FourierDecayAlt_P_B2x2_invM_meas
import Theorems.hex_ca.hex_41.Thm_Formalism_FourierDecayAlt_P_B2x9_invM_meas
import Theorems.hex_f8.hex_51.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_invM_meas
import Theorems.hex_b1.hex_9e.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_mulM_meas
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_f8.hex_59.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_invM_meas
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal NNReal
open GlobalTheory GlobalTheory.DoubleCosetMeasure
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RankOneEmbeddings
variable {k r : ℕ}
attribute [local fun_prop] In.mulM_meas R1.invM_meas In.sgF_meas

theorem GlobalTheory.DoubleCosetMeasure.orbital_eq {z z' : Fin (2 * r + k + 1) → ℂ} {μW μN μW' : Measure (Mt k r)}
    [SFinite μW] [SFinite μN] [SFinite μW']
    (hW : B.IsHaarOn (UWset k r z) μW) (hW' : B.IsHaarOn (UWset k r z') μW') (hN : B.IsHaarOn (Nset k r) μN)
    (hc : ∀ h ∈ UWset k r z, μN.map (conjM h) = μN) (hc' : ∀ h ∈ UWset k r z', μN.map (conjM h) = μN)
    (g : Mt k r) (f : Mt k r → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : B.SS k r, f (In.sgF (p, g)) ∂((μW.prod μN).prod (μW'.prod μN)) =
      ∫⁻ p, f (act2 (Matrix.of g) p) ∂((muProd μW μN).prod (muProd μW' μN)) := by sorry
