-- Prove2me | Theorems.hex_61.hex_92.Thm_P2M_Formalism_L2_S_Pv_AmpNZTie_be_dil__49f06d354f64
-- name    : P2M_Formalism_L2_S_Pv_AmpNZTie_be_dil__49f06d354f64
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:17:59.860079+00:00
-- url     : https://prove2.me/theorems/6192f11d-d26d-59ab-96a4-ac8c3242f032
-- title:
--   P2 M Formalism L2 S Pv Amp NZTie be dil  49f06d354f64: P2 M Formalism L2 S Pv Amp NZTie be dil  49f06d354f64
-- statement:
--   The P2 M Formalism L2 S Pv Amp NZTie be dil  49f06d354f64 construction uses the P2 M Formalism L2 S Pv Amp NZTie be dil  49f06d354f64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L287-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/AmpNZTie.lean#L287-L358

import Definitions.hex_0f.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_BetaCut
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_4b.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpBig
import Definitions.hex_9b.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionElement
import Definitions.hex_c8.hex_8d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfUnfold
import Definitions.hex_53.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PeriodG
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_57.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpNZTie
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
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.AmpNZTie
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.S.Pv.Frames Formalism.MainNotions.S.Pv.LemmaJ
variable {k r : ℕ}

theorem P2M_Formalism_L2_S_Pv_AmpNZTie_be_dil__49f06d354f64 (L : LocBessel k r) (ka : ℝ) (hka : 0 < ka) [SigmaFinite L.μN] (v w : L.Hs) :
    Formalism.FourierDecayAlt.ThreeDimData.be (stdL L ka hka).z' cStd (stdL L ka hka).π' (turnL L ka).σ (stdL L ka hka).μW' (stdL L ka hka).μN
              ((turnL L ka).σ (dMi k r ka⁻¹ 1) v) ((turnL L ka).σ (dMi k r ka⁻¹ 1) w) =
      Formalism.FourierDecayAlt.ThreeDimData.be L.z' (cOfDpsi (ka : ℂ)) (turnL L ka).π' (turnL L ka).σ L.μW' L.μN v w := by sorry

alias «Formalism».«L2».«S».«Pv».«AmpNZTie».«be_dil'» := P2M_Formalism_L2_S_Pv_AmpNZTie_be_dil__49f06d354f64
