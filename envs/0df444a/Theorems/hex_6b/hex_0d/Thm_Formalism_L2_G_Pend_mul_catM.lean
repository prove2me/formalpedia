-- Prove2me | Theorems.hex_6b.hex_0d.Thm_Formalism_L2_G_Pend_mul_catM
-- name    : Formalism.L2.G.Pend.mul_catM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:42:55.800425+00:00
-- url     : https://prove2.me/theorems/6b0d7ac4-b95a-4b15-bb53-f5d74e76bd7e
-- title:
--   Pend: mul cat M
-- statement:
--   The Pend construction uses the mul cat M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L20-L24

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

theorem Formalism.L2.G.Pend.mul_catM {n : ℕ} (l : ℕ) (B A : Matrix (Fin n) (Fin n) R) (x : Fin n → ℕ → R) :
    B * catM l A x = catM l (B * A) (mulC B x) := by sorry
