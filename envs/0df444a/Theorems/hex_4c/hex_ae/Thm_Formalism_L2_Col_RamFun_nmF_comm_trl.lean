-- Prove2me | Theorems.hex_4c.hex_ae.Thm_Formalism_L2_Col_RamFun_nmF_comm_trl
-- name    : Formalism.L2.Col.RamFun.nmF_comm_trl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:26:21.822145+00:00
-- url     : https://prove2.me/theorems/4cae4581-fad9-5226-b313-ff606c3c9f4d
-- title:
--   Ram Fun: nm F comm trl
-- statement:
--   The Ram Fun construction uses the nm F comm trl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L75-L76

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

theorem Formalism.L2.Col.RamFun.nmF_comm_trl (i : ι) (b : ∀ i, G i) : Commute (nmF K M (G := G) i) (trl K M b) := by sorry
