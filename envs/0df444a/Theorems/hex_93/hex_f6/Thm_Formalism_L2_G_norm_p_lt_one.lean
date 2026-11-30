-- Prove2me | Theorems.hex_93.hex_f6.Thm_Formalism_L2_G_norm_p_lt_one
-- name    : Formalism.L2.G.norm_p_lt_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:57:22.726233+00:00
-- url     : https://prove2.me/theorems/93f6da19-4512-4dbc-a607-9d2190fa2c41
-- title:
--   G: norm p lt one
-- statement:
--   The G construction uses the norm p lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ICIntCp.lean#L63-L70

import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [hp : Fact p.Prime]

theorem Formalism.L2.G.norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by sorry
