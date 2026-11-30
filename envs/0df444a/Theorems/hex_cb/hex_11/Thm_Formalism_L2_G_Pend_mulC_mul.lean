-- Prove2me | Theorems.hex_cb.hex_11.Thm_Formalism_L2_G_Pend_mulC_mul
-- name    : Formalism.L2.G.Pend.mulC_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:42:17.068286+00:00
-- url     : https://prove2.me/theorems/cb117804-ad90-47db-a382-f2372ede60a2
-- title:
--   Pend: mul C mul
-- statement:
--   The Pend construction uses the mul C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L26-L32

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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.mulC_mul {n n' n'' : ℕ} (A : Matrix (Fin n'') (Fin n') R) (B : Matrix (Fin n') (Fin n) R) (x : Fin n → ℕ → R) :
    mulC (A * B) x = mulC A (mulC B x) := by sorry
