-- Prove2me | Theorems.hex_4c.hex_9c.Thm_Formalism_L2_G_Pend_sum_colHt
-- name    : Formalism.L2.G.Pend.sum_colHt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:59:55.781066+00:00
-- url     : https://prove2.me/theorems/4c9c2f2e-67ae-433c-9222-12968b5be4f5
-- title:
--   Pend: sum col Ht
-- statement:
--   The Pend construction uses the sum col Ht property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L357-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L357-L378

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

theorem Formalism.L2.G.Pend.sum_colHt (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) :
    ((∑ k : Fin (cMu X j v s).toNat, X.colHt v (j + 1) s k.val : ℕ) : ℤ) = szMu X j v s := by sorry
