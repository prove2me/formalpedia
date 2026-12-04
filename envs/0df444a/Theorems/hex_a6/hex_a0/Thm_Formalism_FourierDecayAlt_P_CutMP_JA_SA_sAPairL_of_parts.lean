-- Prove2me | Theorems.hex_a6.hex_a0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_sAPairL_of_parts
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAPairL_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:54:34.851684+00:00
-- url     : https://prove2.me/theorems/a6a0f2d0-aed4-513f-ae0b-4b54de0d693d
-- title:
--   SA: s APair L of parts
-- statement:
--   The SA construction uses the s APair L of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLAsm.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLAsm.lean#L104-L105

import Definitions.hex_56.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairL
import Definitions.hex_4e.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGroupAdjPair
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_43.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLZero
import Definitions.hex_47.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open NumberField Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.sAPairL_of_parts (hF : JAFFStable) (hL : SALocal) (hE : SAExh) (hJC : SAJCommC) (hB3 : CompactSupportClassMembership) : SAPairL := by sorry
