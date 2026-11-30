-- Prove2me | Theorems.hex_c8.hex_60.Thm_Formalism_MainNotions_Inhab_mem_TT_iff_image
-- name    : Formalism.MainNotions.Inhab.mem_TT_iff_image
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:07:42.401708+00:00
-- url     : https://prove2.me/theorems/c8604d11-4a34-5b8a-a89e-5a24d151d19d
-- title:
--   Inhab: mem TT iff image
-- statement:
--   The Inhab construction uses the mem TT iff image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L123-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesAsm.lean#L123-L128

import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Definitions.hex_44.hex_ca.Def_Formalism_SharpRestriction_InertJacobiLevels_LambdaRealEqShiftedWeight
import Definitions.hex_31.hex_01.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.mem_TT_iff_image {D : D7} (t : G.HH D) : t ∈ D.host.TT ↔ t.val ∈ D.host.TT.image Formalism.HC.Frame.A.val := by sorry
