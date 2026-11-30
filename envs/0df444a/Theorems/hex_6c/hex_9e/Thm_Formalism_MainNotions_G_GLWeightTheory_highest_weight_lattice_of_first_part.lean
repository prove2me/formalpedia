-- Prove2me | Theorems.hex_6c.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_lattice_of_first_part
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_weight_lattice_of_first_part
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:06.215172+00:00
-- url     : https://prove2.me/theorems/6c9e00bb-49bd-544a-b95c-e400336f21f8
-- title:
--   GLWeight Theory: highest weight lattice of first part
-- statement:
--   The GLWeight Theory construction uses the highest weight lattice of first part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightLatticeOfFirstPart.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightLatticeOfFirstPart.lean#L18-L23

import Definitions.hex_24.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesSubmodule
import Definitions.hex_d1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightLatticeOfFirstPart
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

theorem Formalism.MainNotions.G.GLWeightTheory.highest_weight_lattice_of_first_part (D : Formalism.BasicNotions.D7) (h : LatticeNablaDeltaBound) : NablaDeltaComparisonField D := by sorry
