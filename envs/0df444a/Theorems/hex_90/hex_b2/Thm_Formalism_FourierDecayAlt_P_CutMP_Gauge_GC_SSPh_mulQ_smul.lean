-- Prove2me | Theorems.hex_90.hex_b2.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_SSPh_mulQ_smul
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSPh.mulQ_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:34:21.439849+00:00
-- url     : https://prove2.me/theorems/90b261fc-cbb1-5a34-9b0b-a5c7a62a8762
-- title:
--   SSPh: mul Q smul
-- statement:
--   The SSPh construction uses the mul Q smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSPhase.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTSSPhase.lean#L61-L62

import Definitions.hex_1d.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhaseA
import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_9d.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeA
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_12.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSPhase
import Theorems.hex_b7.hex_f0.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSPh
open Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSPh.mulQ_smul (P : M.Par) (x : (MA.DQ P).Pr) (c : ℂ) (f : MA.SmQ P.r P.TT) :
    mulQ P x (c • f) = c • mulQ P x f := by sorry
