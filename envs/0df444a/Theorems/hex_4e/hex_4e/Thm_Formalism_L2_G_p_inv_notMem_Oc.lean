-- Prove2me | Theorems.hex_4e.hex_4e.Thm_Formalism_L2_G_p_inv_notMem_Oc
-- name    : Formalism.L2.G.p_inv_notMem_Oc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:03.832834+00:00
-- url     : https://prove2.me/theorems/4e4e1bf6-c91c-5310-b6ed-03a1cc928c3f
-- title:
--   G: p inv not Mem Oc
-- statement:
--   The G construction uses the p inv not Mem Oc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L72-L81

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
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
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.G.p_inv_notMem_Oc : (p : Kc p)⁻¹ ∉ Oc p := by sorry
