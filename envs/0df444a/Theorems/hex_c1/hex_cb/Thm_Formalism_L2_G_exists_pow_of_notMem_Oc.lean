-- Prove2me | Theorems.hex_c1.hex_cb.Thm_Formalism_L2_G_exists_pow_of_notMem_Oc
-- name    : Formalism.L2.G.exists_pow_of_notMem_Oc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:18:21.982443+00:00
-- url     : https://prove2.me/theorems/c1cb7484-438a-5a15-b5ad-9b3e2f5aac21
-- title:
--   G: exists pow of not Mem Oc
-- statement:
--   The G construction uses the exists pow of not Mem Oc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L295-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/IntermediateMapWittQuadratic.lean#L295-L313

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
variable (n : ℕ)
variable {p n}

theorem Formalism.L2.G.exists_pow_of_notMem_Oc {x : Kc p} (hx : x ∉ Oc p) :
    ∃ (e : ℕ) (d : Kc p), d ∈ Oc p ∧ x⁻¹ ^ e = (p : Kc p) * d := by sorry
