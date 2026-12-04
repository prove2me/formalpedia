-- Prove2me | Theorems.hex_8c.hex_cf.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_pull
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:01.921417+00:00
-- url     : https://prove2.me/theorems/8ccf5dd4-0710-560b-974d-42fc6a80474b
-- title:
--   Block Metrics: blk pull
-- statement:
--   The Block Metrics construction uses the blk pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L210-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L210-L214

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

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_pull {a b c : ℕ} (V : Matrix (Fin a) (Fin b) α) (W : Matrix (Fin a) (Fin c) α)
    (C : Matrix (Fin b) (Fin c) α) (H : Matrix (Fin a) (Fin a) α) (hC : V * C = W) :
    Wᴴ * H * W = Cᴴ * (Vᴴ * H * V) * C := by sorry
