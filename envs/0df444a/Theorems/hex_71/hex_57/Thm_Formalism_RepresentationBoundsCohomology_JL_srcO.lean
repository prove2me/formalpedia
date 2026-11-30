-- Prove2me | Theorems.hex_71.hex_57.Thm_Formalism_RepresentationBoundsCohomology_JL_srcO
-- name    : Formalism.RepresentationBoundsCohomology.JL.srcO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:33:37.510693+00:00
-- url     : https://prove2.me/theorems/71572142-c4f1-467a-b04a-4c8101763cc0
-- title:
--   JL: src O
-- statement:
--   The JL construction uses the src O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L60-L64

import Definitions.hex_9f.hex_34.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Statement
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JL.srcO : StatSrcO := by sorry
