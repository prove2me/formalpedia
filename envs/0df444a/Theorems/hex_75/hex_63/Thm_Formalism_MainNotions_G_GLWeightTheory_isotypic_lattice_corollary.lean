-- Prove2me | Theorems.hex_75.hex_63.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_lattice_corollary
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_lattice_corollary
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:56.991645+00:00
-- url     : https://prove2.me/theorems/7563e04d-84ce-4b9e-873a-c911cd9a1434
-- title:
--   GLWeight Theory: isotypic lattice corollary
-- statement:
--   The GLWeight Theory construction uses the isotypic lattice corollary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicLatticeCorollary.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicLatticeCorollary.lean#L10-L11

import Definitions.hex_e7.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesStable
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
import Definitions.hex_d1.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsNonzeroMultipleMemLattice
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice
import Definitions.hex_28.hex_7f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicLatticeCorollary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_lattice_corollary (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h12 : NablaDeltaComparisonField D) : TranslateCorollaryField D := by sorry
