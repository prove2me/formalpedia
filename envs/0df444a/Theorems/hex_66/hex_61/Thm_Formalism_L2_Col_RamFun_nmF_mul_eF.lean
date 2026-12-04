-- Prove2me | Theorems.hex_66.hex_61.Thm_Formalism_L2_Col_RamFun_nmF_mul_eF
-- name    : Formalism.L2.Col.RamFun.nmF_mul_eF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:26:11.570151+00:00
-- url     : https://prove2.me/theorems/666138a3-a3c7-59e2-b518-f03188a363d5
-- title:
--   Ram Fun: nm F mul e F
-- statement:
--   The Ram Fun construction uses the nm F mul e F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L151-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L151-L154

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]

theorem Formalism.L2.Col.RamFun.nmF_mul_eF (i : ι) : nmF K M i * eF K G M i = 0 := by sorry
