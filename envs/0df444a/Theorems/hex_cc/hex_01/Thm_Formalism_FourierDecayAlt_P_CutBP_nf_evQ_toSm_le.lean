-- Prove2me | Theorems.hex_cc.hex_01.Thm_Formalism_FourierDecayAlt_P_CutBP_nf_evQ_toSm_le
-- name    : Formalism.FourierDecayAlt.P.CutBP.nf_evQ_toSm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:59:46.527997+00:00
-- url     : https://prove2.me/theorems/cc018228-9807-55e3-ab9f-9ecf40515d4e
-- title:
--   Cut BP: nf ev Q to Sm le
-- statement:
--   The Cut BP construction uses the nf ev Q to Sm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTrNormKB.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTrNormKB.lean#L15-L19

import Definitions.hex_50.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDomCore
import Definitions.hex_03.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLemB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_62.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTrNormKB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants MeasureTheory
noncomputable section
variable {P : M.Par}

theorem Formalism.FourierDecayAlt.P.CutBP.nf_evQ_toSm_le (u : MA.Qp P.r P.TT → ℂ) (q : MA.Qp P.r P.TT) : ‖MA.evQ P (MA.toSm P u) q‖ ≤ ‖u q‖ := by sorry
