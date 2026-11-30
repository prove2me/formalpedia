-- Prove2me | Theorems.hex_d9.hex_51.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_KLR_exp_conj
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR.exp_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:24.257175+00:00
-- url     : https://prove2.me/theorems/d9510f9b-e160-5ceb-a068-e0af20236940
-- title:
--   KLR: exp conj
-- statement:
--   The KLR construction uses the exp conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLLieGrp.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreKLLieGrp.lean#L46-L52

import Definitions.hex_53.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrpGeo
import Definitions.hex_64.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTKLineCut
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_f1.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLLieGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.KLR.exp_conj {g : Mx k r} (hg : IsUnit g.det) (X : Mx k r) :
    NormedSpace.exp (g * X * g⁻¹) = g * NormedSpace.exp X * g⁻¹ := by sorry
