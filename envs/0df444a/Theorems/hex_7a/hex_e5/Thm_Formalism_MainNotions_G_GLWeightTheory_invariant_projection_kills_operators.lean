-- Prove2me | Theorems.hex_7a.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_invariant_projection_kills_operators
-- name    : Formalism.MainNotions.G.GLWeightTheory.invariant_projection_kills_operators
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:24.090128+00:00
-- url     : https://prove2.me/theorems/7ae5146d-2639-5685-bc1e-02a791c852f8
-- title:
--   GLWeight Theory: invariant projection kills operators
-- statement:
--   The GLWeight Theory construction uses the invariant projection kills operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L356-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L356-L358

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.invariant_projection_kills_operators (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : OperatorsKillInvariantProjection := by sorry
