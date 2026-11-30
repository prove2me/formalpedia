-- Prove2me | Theorems.hex_68.hex_ee.Thm_Formalism_MainNotions_V_Pf_V3_strictAnti_wts
-- name    : Formalism.MainNotions.V.Pf.V3.strictAnti_wts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:15.063931+00:00
-- url     : https://prove2.me/theorems/68eeb0c6-2476-521b-af2a-68528bbbc0dd
-- title:
--   V3: strict Anti wts
-- statement:
--   The V3 construction uses the strict Anti wts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/SigThreeSetFiniteOverField.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/SigThreeSetFiniteOverField.lean#L102-L105

import Mathlib
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Definitions.hex_a6.hex_a7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers
import Definitions.hex_13.hex_a0.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_SigThreeSetFiniteOverField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField IsDedekindDomain Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V3
variable {D : D7} (V : VData D)

theorem Formalism.MainNotions.V.Pf.V3.strictAnti_wts {e : ℕ} (he : 1 ≤ e) : StrictAnti ![(e : ℤ), 0, -(e : ℤ)] := by sorry
