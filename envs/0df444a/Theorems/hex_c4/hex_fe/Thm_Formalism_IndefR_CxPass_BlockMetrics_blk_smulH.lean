-- Prove2me | Theorems.hex_c4.hex_fe.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_smulH
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_smulH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:16.373156+00:00
-- url     : https://prove2.me/theorems/c4feeab0-44c0-5448-b6ab-5c8d6526a4b7
-- title:
--   Block Metrics: blk smul H
-- statement:
--   The Block Metrics construction uses the blk smul H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L328-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L328-L334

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
variable {K : Type} [Field K] [StarRing K]

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_smulH {a b c : ℕ} (H : Matrix (Fin a) (Fin a) K) (Vg : Matrix (Fin a) (Fin b) K)
    (Vb : Matrix (Fin a) (Fin c) K) (C : Matrix (Fin b) (Fin c) K) (Hg : Matrix (Fin b) (Fin b) K)
    (Hb : Matrix (Fin c) (Fin c) K) (k : K) (hk : k ≠ 0) (hHg : Hg = Vgᴴ * H * Vg)
    (hHb : Hb = k⁻¹ • (Vbᴴ * H * Vb)) (hC : Vg * C = Vb) : k • Hb = Cᴴ * Hg * C := by sorry
