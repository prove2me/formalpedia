-- Prove2me | Theorems.hex_d9.hex_75.Thm_Formalism_L2_G_Pend_blk_le
-- name    : Formalism.L2.G.Pend.blk_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:46:48.884594+00:00
-- url     : https://prove2.me/theorems/d975c6b3-406f-5dff-a2d5-f4a95db1144b
-- title:
--   Pend: blk le
-- statement:
--   The Pend construction uses the blk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L270-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L270-L276

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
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

theorem Formalism.L2.G.Pend.blk_le (k1 t j i : ℕ) (h1 : k1 + 1 < i) (h2 : i ≤ NN k1 t (j + 1)) : (i - (k1 + 2)) / (t + 1) + 1 ≤ j + 1 := by sorry
