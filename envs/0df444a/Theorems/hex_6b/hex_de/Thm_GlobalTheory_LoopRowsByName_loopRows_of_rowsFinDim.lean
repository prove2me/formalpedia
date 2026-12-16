-- Prove2me | Theorems.hex_6b.hex_de.Thm_GlobalTheory_LoopRowsByName_loopRows_of_rowsFinDim
-- name    : GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T13:48:02.059668+00:00
-- url     : https://prove2.me/theorems/6bde8e68-e314-506c-a6ee-f1f999838017
-- title:
--   Loop Rows By Name: loop Rows of rows Fin Dim
-- statement:
--   The Loop Rows By Name construction uses the loop Rows of rows Fin Dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LoopRowOfFiniteDim.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LoopRowOfFiniteDim.lean#L27-L32

import Mathlib
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_3d.hex_68.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_MassLandSt
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_96.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TheoremSRecursion
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_aa.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowsOfLargeGapDiscreteSeriesStatement
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HypOfUniqGap
import Definitions.hex_77.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselMultiplicityOneLargeGapAndWhittakerBesselStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefPointwiseBoundUnconditionalStatement
import Definitions.hex_ff.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RanksFramesClosed
import Definitions.hex_32.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WuDecayOfGap
import Definitions.hex_e2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoopRowOfFiniteDim
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.ThmSOwn
open GlobalTheory GlobalTheory.LoopRowsByName

theorem GlobalTheory.LoopRowsByName.loopRows_of_rowsFinDim :
    Formalism.L2.SG.RowsDef.RowsFinDim → (∀ D : D7, RT.MassRatioUnderVolume D) → ∀ (𝒞 : FamClass), Formalism.L2.TSel 𝒞 →
      ∀ sel : SSel 𝒞, (∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) → LoopRowS 3 𝒞 sel := by sorry
