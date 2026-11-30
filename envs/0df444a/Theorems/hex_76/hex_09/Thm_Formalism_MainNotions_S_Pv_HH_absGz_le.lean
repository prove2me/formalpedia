-- Prove2me | Theorems.hex_76.hex_09.Thm_Formalism_MainNotions_S_Pv_HH_absGz_le
-- name    : Formalism.MainNotions.S.Pv.HH.absGz_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:39:49.527648+00:00
-- url     : https://prove2.me/theorems/76095654-9929-5908-8304-e7729be16e2a
-- title:
--   HH: abs Gz le
-- statement:
--   The HH construction uses the abs Gz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L15-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L15-L36

import Definitions.hex_6a.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_OneLeProdMax
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.S.Pv.HH.absGz_le (Z : GramM D) {b C β T T' : ℝ} (hb : 0 < b) (hβ : 1 ≤ β) (hT0 : 0 ≤ T) (hT : T ≤ β)
    (hT0' : 0 ≤ T') (hT' : T' ≤ β) (hr : 1 ≤ D.R.rS) (τ : D.what₂.Tau) :
    |Cnt.Gz D T T' Z τ| ≤ 2 * β ^ 2 * (b ^ (C * (D.R.m : ℝ) ^ 2) * Formalism.MainNotions.GramProductBounds.Pt D b C Z τ) ^ 2 := by sorry
