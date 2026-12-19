-- Prove2me | Theorems.hex_6d.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutBP_nfPolQuadAll_ofCpt
-- name    : Formalism.FourierDecayAlt.P.CutBP.nfPolQuadAll_ofCpt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:44:14.656525+00:00
-- url     : https://prove2.me/theorems/6d4c1bf5-40be-5570-a324-c358babbb189
-- title:
--   Cut BP: nf Pol Quad All of Cpt
-- statement:
--   The Cut BP construction uses the nf Pol Quad All of Cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1946-L1995
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutMainCpt.lean#L1946-L1995

import Lean
import Definitions.hex_ed.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptManual
import Definitions.hex_c4.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutCptCopy
import Definitions.hex_af.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMainCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 0

theorem Formalism.FourierDecayAlt.P.CutBP.nfPolQuadAll_ofCpt :
  Formalism.FourierDecayAlt.P.CutBP.TopDMeasCpt →
    Formalism.FourierDecayAlt.P.CutBP.NFApxDomAll → Formalism.FourierDecayAlt.P.CutBP.NFPolQuadAllCpt := by sorry
