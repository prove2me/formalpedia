-- Prove2me | Theorems.hex_c7.hex_81.Thm_Formalism_ExponentWindows_E_theorem_E_all_parts
-- name    : Formalism.ExponentWindows.E.theorem_E_all_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:25:11.472676+00:00
-- url     : https://prove2.me/theorems/c7814104-2b30-56bc-9ce1-9dc39ae19703
-- title:
--   E: theorem E all parts
-- statement:
--   The E construction uses the theorem E all parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/FinalE.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/FinalE.lean#L11-L12

import Mathlib
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Definitions.hex_01.hex_a8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_BaseGamC
import Definitions.hex_61.hex_b8.Def_Formalism_DistinguishedUnitIdeals_FinalE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E

theorem Formalism.ExponentWindows.E.theorem_E_all_parts : RhoExists ∧ RhoLin ∧ RhoFun ∧ Step1 ∧ ThmEAssembly := by sorry
