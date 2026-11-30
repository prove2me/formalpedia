-- Prove2me | Theorems.hex_77.hex_dd.Thm_Formalism_MainNotions_Gaps_T0_msup_mul_le
-- name    : Formalism.MainNotions.Gaps.T0.msup_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:47.429327+00:00
-- url     : https://prove2.me/theorems/77ddc770-3778-5151-b64b-7098e7114184
-- title:
--   T0: msup mul le
-- statement:
--   The T0 construction uses the msup mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L40-L45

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

theorem Formalism.MainNotions.Gaps.T0.msup_mul_le (X : PJ D B P j) (w w' : WeightFamilies.Wt D j) :
    X.Msup w * X.Msup w' ≤ X.Msup (wadd w w') := by sorry
