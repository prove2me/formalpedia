-- Prove2me | Theorems.hex_be.hex_d8.Thm_Formalism_MainNotions_G_GLWeightTheory_dual_lattice_values_mem_scaled
-- name    : Formalism.MainNotions.G.GLWeightTheory.dual_lattice_values_mem_scaled
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:05.764908+00:00
-- url     : https://prove2.me/theorems/bed81b83-bc80-53b9-a8ca-bed03a2c6b71
-- title:
--   GLWeight Theory: dual lattice values mem scaled
-- statement:
--   The GLWeight Theory construction uses the dual lattice values mem scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsNonzeroMultipleMemLattice.lean#L22-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsNonzeroMultipleMemLattice.lean#L22-L45

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_75.hex_8a.Def_Lemmata_GeneralBFactLeftVersion_Imports
import Definitions.hex_d1.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsNonzeroMultipleMemLattice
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

theorem Formalism.MainNotions.G.GLWeightTheory.dual_lattice_values_mem_scaled : DualLatticeDivisibility := by sorry
