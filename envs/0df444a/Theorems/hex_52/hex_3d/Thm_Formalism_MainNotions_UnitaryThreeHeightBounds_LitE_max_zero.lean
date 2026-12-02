-- Prove2me | Theorems.hex_52.hex_3d.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_LitE_max_zero
-- name    : Formalism.MainNotions.UnitaryThreeHeightBounds.LitE.max_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:03:42.283551+00:00
-- url     : https://prove2.me/theorems/523d9219-a06e-5803-8bae-b08838a9434a
-- title:
--   Lit E: max zero
-- statement:
--   The Lit E construction uses the max zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/UnitaryThreeHeightBounds.lean#L761-L764
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/UnitaryThreeHeightBounds.lean#L761-L764

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
open NumberField IsDedekindDomain
variable {D}
variable {V}
variable (D V)

theorem Formalism.MainNotions.UnitaryThreeHeightBounds.LitE.max_zero {D : D7} {V : VData D} {X : SymSp} {β cP cD : ℝ} {aD : ℕ} (h : LitE D V X β cP cD aD) :
    LitE D V X (max β 0) cP cD aD := by sorry
