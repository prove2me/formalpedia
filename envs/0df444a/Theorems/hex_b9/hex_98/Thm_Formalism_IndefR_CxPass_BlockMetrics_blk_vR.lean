-- Prove2me | Theorems.hex_b9.hex_98.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_vR
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_vR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:36.775055+00:00
-- url     : https://prove2.me/theorems/b998917f-366b-5d01-ba39-6d1e21a21881
-- title:
--   Block Metrics: blk v R
-- statement:
--   The Block Metrics construction uses the blk v R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L336-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L336-L341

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

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_vR {a n : ℕ} (vg : Matrix (Fin a) (Fin n) K) (pr : Matrix (Fin n) (Fin a) K)
    (eg A : Matrix (Fin a) (Fin a) K) (h1 : vg * pr = eg) (h2 : eg * A = A * eg) (h3 : pr * vg = 1) :
    vg * (pr * A * vg) = A * vg := by sorry
