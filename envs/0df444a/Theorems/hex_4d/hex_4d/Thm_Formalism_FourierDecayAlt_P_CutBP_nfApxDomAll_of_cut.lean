-- Prove2me | Theorems.hex_4d.hex_4d.Thm_Formalism_FourierDecayAlt_P_CutBP_nfApxDomAll_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfApxDomAll_of_cut
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:15.912651+00:00
-- url     : https://prove2.me/theorems/4d4d6cb2-d24b-51fe-a484-f6b04e68dd3c
-- title:
--   Cut BP: nf Apx Dom All of cut
-- statement:
--   The Cut BP construction uses the nf Apx Dom All of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDom.lean#L75-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFApxDom.lean#L75-L125

import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Definitions.hex_1b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopDom
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_3f.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFApxDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.nfApxDomAll_of_cut (hZ : NFDomZero) (hP : NFDomPtw) (hU : DominatedL2TruncationBound) : NFApxDomAll := by sorry
