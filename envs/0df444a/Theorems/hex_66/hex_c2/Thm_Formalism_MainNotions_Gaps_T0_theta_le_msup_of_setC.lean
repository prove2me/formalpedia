-- Prove2me | Theorems.hex_66.hex_c2.Thm_Formalism_MainNotions_Gaps_T0_theta_le_msup_of_setC
-- name    : Formalism.MainNotions.Gaps.T0.theta_le_msup_of_setC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:43:29.835675+00:00
-- url     : https://prove2.me/theorems/66c2c6db-2302-5a3a-a748-4ed5a1dec9cb
-- title:
--   T0: theta le msup of set C
-- statement:
--   The T0 construction uses the theta le msup of set C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L126-L130

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_dd.hex_aa.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ThetaLeMsupOfSetC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.theta_le_msup_of_setC {large₂ : SizeData₂ D} (X : PJ D B P j) (S : Scal B) {CK C1 A1 : ℝ}
    {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} (h2 : H2 X S ka wL wF)
    (hC : SetC large₂ X CK C1 A1 ka wL wF T nP nW h0) : X.Theta S ka wL wF T ≤ X.Msup ka := by sorry
