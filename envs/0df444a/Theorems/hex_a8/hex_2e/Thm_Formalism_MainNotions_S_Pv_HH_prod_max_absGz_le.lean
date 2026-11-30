-- Prove2me | Theorems.hex_a8.hex_2e.Thm_Formalism_MainNotions_S_Pv_HH_prod_max_absGz_le
-- name    : Formalism.MainNotions.S.Pv.HH.prod_max_absGz_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:38:32.179893+00:00
-- url     : https://prove2.me/theorems/a82e5b47-8993-50ae-8053-5f25e747c5e0
-- title:
--   HH: prod max abs Gz le
-- statement:
--   The HH construction uses the prod max abs Gz le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/ProdMaxGzInvLe.lean#L40-L63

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

theorem Formalism.MainNotions.S.Pv.HH.prod_max_absGz_le (Z : GramM D) {b C β T T' : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (hβ : 1 ≤ β) (hT0 : 0 ≤ T)
    (hT : T ≤ β) (hT0' : 0 ≤ T') (hT' : T' ≤ β) (hr : 1 ≤ D.R.rS) :
    ∏ τ, max 1 |Cnt.Gz D T T' Z τ| ≤ Gbd D b C β Z := by sorry
