-- Prove2me | Theorems.hex_d0.hex_fc.Thm_Formalism_L2_G_Pend_polDel_prod
-- name    : Formalism.L2.G.Pend.polDel_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:41.777947+00:00
-- url     : https://prove2.me/theorems/d0fcc3a9-89db-5896-a488-392c8d0c388a
-- title:
--   Pend: pol Del prod
-- statement:
--   The Pend construction uses the pol Del prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L201-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L201-L210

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.polDel_prod (j : ℕ) (B : ∀ v : X.Pl, Fin (X.G.P.n' v) → (X.Pj j).Xsp) (B' : ∀ v : X.Pl, Fin (X.G.P.n' v) → DA X Kc j)
    (hB : ∀ v s, subD X Kc j (B v s) * numB X Kc j v s = denB X Kc j v s * B' v s) :
    polDel X Kc j (∏ v, ∏ s, B v s) = ∏ v, ∏ s, B' v s := by sorry
