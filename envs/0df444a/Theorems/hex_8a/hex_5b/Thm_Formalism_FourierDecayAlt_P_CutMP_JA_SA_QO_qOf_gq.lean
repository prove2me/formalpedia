-- Prove2me | Theorems.hex_8a.hex_5b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_QO_qOf_gq
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.qOf_gq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:08:33.495298+00:00
-- url     : https://prove2.me/theorems/8a5b0e53-789e-593e-a41a-a8f412974547
-- title:
--   QO: q Of gq
-- statement:
--   The QO construction uses the q Of gq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLQOf.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLQOf.lean#L40-L42

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_e6.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsAgree
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_d1.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLQOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.QO.qOf_gq (Bs : B.RealPlaceData k r Wp Wq) {q : (Fin r → ℂ) × ℂ} (hq : q ∈ JF.QDom k r Bs.z Bs.z') :
    qOf Bs.z Bs.z' (B.gq Bs q) = q := by sorry
