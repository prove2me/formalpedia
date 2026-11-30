-- Prove2me | Theorems.hex_7c.hex_e0.Thm_GlobalTheory_EX_HostVal_eps_div_le_ez
-- name    : GlobalTheory.EX.HostVal.eps_div_le_ez
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:30:06.666911+00:00
-- url     : https://prove2.me/theorems/7ce05100-f17f-5e8b-9bb8-3541f331cc6c
-- title:
--   Host Val: eps div le ez
-- statement:
--   The Host Val construction uses the eps div le ez property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L189-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L189-L190

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
open GlobalTheory.EX.HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}

theorem GlobalTheory.EX.HostVal.eps_div_le_ez (h : HostVal s C8 H) : s.eps / C8 ≤ s.ez := by sorry
