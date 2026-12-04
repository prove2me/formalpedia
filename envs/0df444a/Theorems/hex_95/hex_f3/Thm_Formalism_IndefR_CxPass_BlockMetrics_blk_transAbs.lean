-- Prove2me | Theorems.hex_95.hex_f3.Thm_Formalism_IndefR_CxPass_BlockMetrics_blk_transAbs
-- name    : Formalism.IndefR.CxPass.BlockMetrics.blk_transAbs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:41:19.43688+00:00
-- url     : https://prove2.me/theorems/95f3b3da-05e2-564f-9054-a5efd5ba3ed3
-- title:
--   Block Metrics: blk trans Abs
-- statement:
--   The Block Metrics construction uses the blk trans Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L282-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassMet.lean#L282-L319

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

theorem Formalism.IndefR.CxPass.BlockMetrics.blk_transAbs {N M dg db : ℕ} (Hg : Matrix (Fin N) (Fin N) K) (Hb : Matrix (Fin M) (Fin M) K)
    (zg : Matrix (Fin N) (Fin dg) K) (zb : Matrix (Fin M) (Fin db) K) (Pg : Matrix (Fin dg) (Fin N) K)
    (Pb : Matrix (Fin db) (Fin M) K) (hPg : Pg = orthPr Hg zg) (hPgO : IsOrthProj Hg zg Pg)
    (hPbO : IsOrthProj Hb zb Pb) (CK : Matrix (Fin N) (Fin M) K) (DK : Matrix (Fin M) (Fin N) K)
    (hDC : DK * CK = 1) (hEadj : (CK * DK)ᴴ * Hg = Hg * (CK * DK)) (c : K) (hHb : c • Hb = CKᴴ * Hg * CK)
    (W : Matrix (Fin dg) (Fin dg) K) (hW : CK * DK * zg = zg * W) (V : Matrix (Fin db) (Fin dg) K)
    (hV : DK * zg = zb * V) (J : Matrix (Fin dg) (Fin db) K) (hzJ : zg * J = CK * zb) :
    Pg * (CK * DK) = (Pg * (CK * DK) * zg) * Pg ∧ Pg * CK = J * Pb := by sorry
