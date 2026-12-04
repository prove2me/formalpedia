-- Prove2me | Theorems.hex_8c.hex_52.Thm_Formalism_L2_G_Pend_denD_ne_zero
-- name    : Formalism.L2.G.Pend.denD_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:41:22.485367+00:00
-- url     : https://prove2.me/theorems/8c52ba8f-385d-50cd-ac25-30df345aabeb
-- title:
--   Pend: den D ne zero
-- statement:
--   The Pend construction uses the den D ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetYtMatNeZero.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetYtMatNeZero.lean#L229-L234

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.denD_ne_zero (j : ℕ) : denD X Kc j ≠ 0 := by sorry
