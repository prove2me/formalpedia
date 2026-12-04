-- Prove2me | Theorems.hex_c7.hex_cf.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_dzbQ_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dzbQ_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:03:29.504607+00:00
-- url     : https://prove2.me/theorems/c7cfa99a-929a-536a-ab2a-19d3c9c108a1
-- title:
--   GC: dzb Q apply
-- statement:
--   The GC construction uses the dzb Q apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnGaugeB.lean#L81-L97

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dzbQ_apply (hTT : 0 ≤ P.TT) (f : SmQ P.r P.TT) (q : Qp P.r P.TT) :
    ((dzbQ P f : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q = wirt M.vzb (MA.ext (f : Qp P.r P.TT → ℂ)) q.1 := by sorry
