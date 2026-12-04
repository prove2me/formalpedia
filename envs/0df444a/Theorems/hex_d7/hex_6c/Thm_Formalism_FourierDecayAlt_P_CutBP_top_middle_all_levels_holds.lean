-- Prove2me | Theorems.hex_d7.hex_6c.Thm_Formalism_FourierDecayAlt_P_CutBP_top_middle_all_levels_holds
-- name    : Formalism.FourierDecayAlt.P.CutBP.top_middle_all_levels_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:41:48.681139+00:00
-- url     : https://prove2.me/theorems/d76c869b-bb5e-5ce4-abf5-0ab6015353b5
-- title:
--   Cut BP: top middle all levels holds
-- statement:
--   The Cut BP construction uses the top middle all levels holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L291-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFIdPolTop.lean#L291-L395

import Definitions.hex_90.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPol
import Definitions.hex_99.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFIdPolTop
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
set_option maxHeartbeats 1000000

theorem Formalism.FourierDecayAlt.P.CutBP.top_middle_all_levels_holds : NFTopMidAll := by sorry
