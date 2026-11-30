-- Prove2me | Theorems.hex_af.hex_f3.Thm_Formalism_L2_G_Pend_nuv_le_first
-- name    : Formalism.L2.G.Pend.nuv_le_first
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:00:51.600086+00:00
-- url     : https://prove2.me/theorems/aff3fb76-8910-4cc0-8091-09e56f2e8eff
-- title:
--   Pend: nuv le first
-- statement:
--   The Pend construction uses the nuv le first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L307-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L307-L327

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

theorem Formalism.L2.G.Pend.nuv_le_first (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) (i : ℕ) : X.nuv v (j + 1) s i ≤ X.nuv v (j + 1) s 1 := by sorry
