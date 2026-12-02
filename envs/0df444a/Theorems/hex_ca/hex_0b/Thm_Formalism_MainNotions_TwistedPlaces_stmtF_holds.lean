-- Prove2me | Theorems.hex_ca.hex_0b.Thm_Formalism_MainNotions_TwistedPlaces_stmtF_holds
-- name    : Formalism.MainNotions.TwistedPlaces.stmtF_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:49:15.234331+00:00
-- url     : https://prove2.me/theorems/ca0b4337-cacd-5be7-95e5-6f8fbc419ce0
-- title:
--   Twisted Places: stmt F holds
-- statement:
--   The Twisted Places construction uses the stmt F holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1160-L1160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExportBoundOfAdmissible.lean#L1160-L1160

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.TwistedPlaces.stmtF_holds {eps : ℝ} (Fm : FamP eps) : KudlaFamilyStatement Fm := by sorry
