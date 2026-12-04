-- Prove2me | Theorems.hex_5c.hex_16.Thm_Formalism_L2_G_Pend_odd_block
-- name    : Formalism.L2.G.Pend.odd_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:05:42.568883+00:00
-- url     : https://prove2.me/theorems/5c163660-ec2a-5238-a339-2c52b1ac6ced
-- title:
--   Pend: odd block
-- statement:
--   The Pend construction uses the odd block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L140-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L140-L167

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

theorem Formalism.L2.G.Pend.odd_block (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (x : Fin (NN X.G.P.m X.t j) → ℕ → DA X Kc j)
    (c : ℕ) (h : Fin c → ℕ) (hh : ∀ k, h k ≤ NN X.G.P.m X.t j) (hc : (c : ℤ) = cMu X j v s)
    (hs : ((∑ k, h k : ℕ) : ℤ) = szMu X j v s) :
    (∏ k, (catM (h k) (YtMat X Kc j v s).adjugate x).det) *
        ((yMat X Kc j v s).det ^ (exY X j v s).toNat * (YtMat X Kc j v s).det ^ (exT X j v s).toNat) =
      (yMat X Kc j v s).det ^ (-exY X j v s).toNat * (YtMat X Kc j v s).det ^ (-exT X j v s).toNat *
        ∏ k, (catM (h k) (yMat X Kc j v s) (mulC (dMat X Kc j v s).transpose x)).det := by sorry
