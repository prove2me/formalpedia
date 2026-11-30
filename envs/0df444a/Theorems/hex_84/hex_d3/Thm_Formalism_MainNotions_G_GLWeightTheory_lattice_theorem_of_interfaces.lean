-- Prove2me | Theorems.hex_84.hex_d3.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_of_interfaces
-- name    : Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_interfaces
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:50.84828+00:00
-- url     : https://prove2.me/theorems/84d3130c-5193-53b5-87dc-7d00dfc166da
-- title:
--   GLWeight Theory: lattice theorem of interfaces
-- statement:
--   The GLWeight Theory construction uses the lattice theorem of interfaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L107-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L107-L119

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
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

theorem Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_interfaces (D : Formalism.BasicNotions.D7) (h : InvariantDenominatorEllPBound) (hTop : IsotypicSubmodulesSpanTop) (hRes : RestrictionIsRepresentation) (hHom : HomSpaceIsRepresentation)
    (hInv : InvariantProjectionExists) (hTh : IsotypicProjectorTraceFormula) (hB : LatticeAdaptedBasisExists) (hLat : HomLatticeDividedPowerStable) (hEll : HomRepEllBoundedByTarget) :
    IsotypicProjectorTheoremField D := by sorry
