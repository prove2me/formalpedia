-- Prove2me | Theorems.hex_61.hex_8f.Thm_Formalism_MainNotions_Gaps_T0_mlat_mul
-- name    : Formalism.MainNotions.Gaps.T0.mlat_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:48.212717+00:00
-- url     : https://prove2.me/theorems/618f389a-a1c4-5bb6-a59f-c8b9ea1020ff
-- title:
--   T0: mlat mul
-- statement:
--   The T0 construction uses the mlat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ThetaLeMsupOfSetC.lean#L32-L38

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

theorem Formalism.MainNotions.Gaps.T0.mlat_mul (X : PJ D B P j) (w w' : WeightFamilies.Wt D j) {F : B.Cusp j w} {G : B.Cusp j w'}
    (hF : F ∈ B.Mlat j w) (hG : G ∈ B.Mlat j w') :
    ∃ H ∈ B.Mlat j (wadd w w'), X.inc w F * X.inc w' G = X.inc (wadd w w') H := by sorry
