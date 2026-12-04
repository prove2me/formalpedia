-- Prove2me | Theorems.hex_84.hex_44.Thm_Formalism_L2_Col_RamFun_nmF_mem_offAlg
-- name    : Formalism.L2.Col.RamFun.nmF_mem_offAlg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:26:22.872533+00:00
-- url     : https://prove2.me/theorems/8444493e-46dc-54cc-a269-5ddbc7c73935
-- title:
--   Ram Fun: nm F mem off Alg
-- statement:
--   The Ram Fun construction uses the nm F mem off Alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L70-L73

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]

theorem Formalism.L2.Col.RamFun.nmF_mem_offAlg {i j : ι} (h : j ≠ i) : nmF K M (G := G) j ∈ offAlg K G M i := by sorry
