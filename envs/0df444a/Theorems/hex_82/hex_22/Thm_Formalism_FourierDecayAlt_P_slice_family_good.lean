-- Prove2me | Theorems.hex_82.hex_22.Thm_Formalism_FourierDecayAlt_P_slice_family_good
-- name    : Formalism.FourierDecayAlt.P.slice_family_good
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:28:37.565728+00:00
-- url     : https://prove2.me/theorems/82221cfc-5751-5ec8-8182-15b048c859e5
-- title:
--   P: slice family good
-- statement:
--   The P construction uses the slice family good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSliceFamGood.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSliceFamGood.lean#L10-L12

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_3f.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGAsm
import Definitions.hex_6a.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGGfStep
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
import Definitions.hex_79.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGParamSmooth
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
import Definitions.hex_8a.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSliceFamGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.slice_family_good : CutSH.SliceFamGood := by sorry
