-- Prove2me | Theorems.hex_99.hex_8f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_BM_ampDD_thm
-- name    : Formalism.MainNotions.S.Pv.AmpDDPf.BM.ampDD_thm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:41:39.811886+00:00
-- url     : https://prove2.me/theorems/998f8bd2-bf89-5593-8f1f-5577d3b836f4
-- title:
--   BM: amp DD thm
-- statement:
--   The BM construction uses the amp DD thm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AmplitudeOrbitalIntegral.lean#L49-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AmplitudeOrbitalIntegral.lean#L49-L87

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Theorems.hex_b2.hex_4c.Thm_Formalism_L2_SG_AmpOrbClosed_ampDD_thm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.dupNamespace false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.BM
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Pv.AmpDDPf

theorem Formalism.MainNotions.S.Pv.AmpDDPf.BM.ampDD_thm : Formalism.MainNotions.S.Pv.AmpDD.BM.AmpDD := by sorry
