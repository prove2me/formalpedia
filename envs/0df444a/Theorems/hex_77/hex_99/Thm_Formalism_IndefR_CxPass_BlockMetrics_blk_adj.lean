-- Prove2me | Theorems.hex_77.hex_99.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_adj
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:32:34.337965+00:00
-- url     : https://prove2.me/theorems/77993491-6f70-5a73-862c-777238154161
-- title:
--   Block Metrics: blk adj
-- statement:
--   The Block Metrics construction uses the blk adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L191-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L191-L199

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {α : Type} [CommRing α] [StarRing α]

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_adj {a b : ℕ} (V : Matrix (Fin a) (Fin b) α) (T T' : Matrix (Fin b) (Fin b) α)
    (F F' H : Matrix (Fin a) (Fin a) α) (hT : V * T = F * V) (hT' : V * T' = F' * V)
    (hF : F'ᴴ * H = H * F) : T'ᴴ * (Vᴴ * H * V) = (Vᴴ * H * V) * T := by sorry
