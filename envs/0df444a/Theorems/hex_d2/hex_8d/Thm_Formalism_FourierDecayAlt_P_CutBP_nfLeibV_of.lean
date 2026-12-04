-- Prove2me | Theorems.hex_d2.hex_8d.Thm_Formalism_FourierDecayAlt_P_CutBP_nfLeibV_of
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfLeibV_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:57:26.894106+00:00
-- url     : https://prove2.me/theorems/d28d07c4-8873-5265-a966-11e7b86a8c96
-- title:
--   Cut BP: nf Leib V of
-- statement:
--   The Cut BP construction uses the nf Leib V of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibAsm.lean#L152-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFLeibAsm.lean#L152-L202

import Definitions.hex_d1.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeib
import Definitions.hex_04.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointLeibnizExpansion
import Definitions.hex_c0.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibAsm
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutBP.nfLeibV_of (hO : NFLeibOps) (hB : NFLeibBd) (hV : NFVLin) : NFLeibV := by sorry
