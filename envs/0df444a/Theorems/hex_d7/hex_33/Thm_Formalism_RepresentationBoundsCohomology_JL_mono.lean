-- Prove2me | Theorems.hex_d7.hex_33.Thm_Formalism_RepresentationBoundsCohomology_JL_mono
-- name    : Formalism.RepresentationBoundsCohomology.JL.mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:10:03.313401+00:00
-- url     : https://prove2.me/theorems/d733687c-4c22-4841-8611-38984839f322
-- title:
--   JL: mono
-- statement:
--   The JL construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/SplitLocalLifts/SplitLocalLiftProofs/NatCastPowSmul.lean#L25-L29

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

theorem Formalism.RepresentationBoundsCohomology.JL.mono : StatMono := by sorry
