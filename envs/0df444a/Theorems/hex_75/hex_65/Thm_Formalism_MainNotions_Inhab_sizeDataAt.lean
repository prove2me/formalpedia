-- Prove2me | Theorems.hex_75.hex_65.Thm_Formalism_MainNotions_Inhab_sizeDataAt
-- name    : Formalism.MainNotions.Inhab.sizeDataAt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:46:43.581151+00:00
-- url     : https://prove2.me/theorems/756540e4-d069-5674-89fd-4c16de329b38
-- title:
--   Inhab: size Data At
-- statement:
--   The Inhab construction uses the size Data At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L178-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/SizeDataAt.lean#L178-L289

import Definitions.hex_d5.hex_7d.Def_Formalism_SharpRestriction_InertJacobiLevels_RayPrimes
import Definitions.hex_1a.hex_c9.Def_Formalism_SharpRestriction_InertJacobiLevels_SizeDataAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField

theorem Formalism.MainNotions.Inhab.sizeDataAt : SizeDataAt := by sorry
