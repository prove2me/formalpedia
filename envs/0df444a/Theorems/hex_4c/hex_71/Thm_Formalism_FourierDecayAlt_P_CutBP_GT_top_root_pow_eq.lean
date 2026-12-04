-- Prove2me | Theorems.hex_4c.hex_71.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_root_pow_eq
-- name    : Formalism.FourierDecayAlt.P.CutBP.GT.top_root_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:40:05.317693+00:00
-- url     : https://prove2.me/theorems/4c71a054-736b-5c32-8c6a-77817cc5cda5
-- title:
--   GT: top root pow eq
-- statement:
--   The GT construction uses the top root pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopB.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermTopB.lean#L29-L36

import Definitions.hex_74.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTop
import Definitions.hex_3d.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCore
import Definitions.hex_0c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.GermRateSplit Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.GT.top_root_pow_eq (m : ℕ) : l2T m ^ (m + 2) = (-1) ^ (m + 3) * l1T m ^ (m + 1) := by sorry
