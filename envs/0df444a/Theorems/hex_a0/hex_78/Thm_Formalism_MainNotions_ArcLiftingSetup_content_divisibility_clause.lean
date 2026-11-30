-- Prove2me | Theorems.hex_a0.hex_78.Thm_Formalism_MainNotions_ArcLiftingSetup_content_divisibility_clause
-- name    : Formalism.MainNotions.ArcLiftingSetup.content_divisibility_clause
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:54:55.989476+00:00
-- url     : https://prove2.me/theorems/a078cf8f-dee3-54fc-a0d2-6a55d5532f6d
-- title:
--   Arc Lifting Setup: content divisibility clause
-- statement:
--   The Arc Lifting Setup construction uses the content divisibility clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L247-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean#L247-L247

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.ArcLiftingSetup.content_divisibility_clause (D : Formalism.BasicNotions.D7) : adm9 D := by sorry
