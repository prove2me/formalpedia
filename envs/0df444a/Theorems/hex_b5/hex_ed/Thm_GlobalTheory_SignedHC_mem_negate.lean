-- Prove2me | Theorems.hex_b5.hex_ed.Thm_GlobalTheory_SignedHC_mem_negate
-- name    : GlobalTheory.SignedHC.mem_negate
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:19:40.85564+00:00
-- url     : https://prove2.me/theorems/b5ed6a85-de00-5ffa-8693-1250b6ed167d
-- title:
--   Signed HC: mem negate
-- statement:
--   The Signed HC construction uses the mem negate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L57-L61

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.mem_negate {S : SPar} {x : ℚ × Bool} : x ∈ negate S ↔ (-x.1, x.2) ∈ S := by sorry
