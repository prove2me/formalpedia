-- Prove2me | Theorems.hex_ab.hex_e7.Thm_Formalism_MainNotions_DIV_RankInputBounds_dPle_of_sig
-- name    : Formalism.MainNotions.DIV.RankInputBounds.dPle_of_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:10.350711+00:00
-- url     : https://prove2.me/theorems/abe7d534-174d-5d4d-8d22-04ff2967cfe8
-- title:
--   Rank Input Bounds: d Ple of sig
-- statement:
--   The Rank Input Bounds construction uses the d Ple of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputBounds.lean#L8-L10

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
import Definitions.hex_c5.hex_fc.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.RankInputBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts

theorem Formalism.MainNotions.DIV.RankInputBounds.dPle_of_sig (D : D7) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (h : ∀ d, min (X.P6.jj d) (X.P6.rk d - X.P6.jj d) ≤ D.R.m) : ConditionalKappaBounds.Rk.DPle D X := by sorry
