-- Prove2me | Theorems.hex_bd.hex_2c.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc__be685a9deb84
-- name    : P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc__be685a9deb84
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:29:06.828573+00:00
-- url     : https://prove2.me/theorems/bd2c12dc-d004-5f4e-86a7-9000267c1f10
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut MP Gauge VLem act A sc  be685a9deb84: P2 M Formalism Fourier Decay Alt P Cut MP Gauge VLem act A sc  be685a9deb84
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut MP Gauge VLem act A sc  be685a9deb84 construction uses the P2 M Formalism Fourier Decay Alt P Cut MP Gauge VLem act A sc  be685a9deb84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVsTr.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGVsTr.lean#L32-L36

import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVTr
import Definitions.hex_9b.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGVsTr
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.VLem
open Formalism.FourierDecayAlt.P.CutMP.Gauge
noncomputable section

theorem P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc__be685a9deb84 (P : M.Par) (l : Fin P.r) (f : M.Ty P → MA.SmQ P.r P.TT) :
    MA.actA P (star (MA.siteA P (MA.DQ P) l).c) f = fun ρ => MA.coordQ (TT := P.TT) (M.vcb l) * f ρ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutMP».«Gauge».«VLem».«actA_sc'» := P2M_Formalism_FourierDecayAlt_P_CutMP_Gauge_VLem_actA_sc__be685a9deb84
