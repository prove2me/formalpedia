-- Prove2me | Theorems.hex_5d.hex_06.Thm_Formalism_L2_Col_RamFun_isProj_eL
-- name    : Formalism.L2.Col.RamFun.isProj_eL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:26:10.177973+00:00
-- url     : https://prove2.me/theorems/5d069b0d-a6aa-5f66-889b-25a879a757c9
-- title:
--   Ram Fun: is Proj e L
-- statement:
--   The Ram Fun construction uses the is Proj e L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean#L212-L218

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
variable [FiniteDimensional K M]

theorem Formalism.L2.Col.RamFun.isProj_eL : LinearMap.IsProj (ramFun K G M) (eL K G M Finset.univ.toList) := by sorry
