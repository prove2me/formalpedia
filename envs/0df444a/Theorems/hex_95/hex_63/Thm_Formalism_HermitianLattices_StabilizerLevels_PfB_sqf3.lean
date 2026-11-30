-- Prove2me | Theorems.hex_95.hex_63.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_sqf3
-- name    : Formalism.HermitianLattices.StabilizerLevels.PfB.sqf3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T19:14:20.354927+00:00
-- url     : https://prove2.me/theorems/9563e074-2ee8-435c-b551-b218aada0836
-- title:
--   Pf B: sqf3
-- statement:
--   The Pf B construction uses the sqf3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/CongruenceSubgroupTorsionFree.lean#L450-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GL3MeanSquares/HookFormulaTorsion/CongruenceSubgroupTorsionFree.lean#L450-L468

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
open Formalism.HermitianLattices.StabilizerLevels.PfB
open NumberField IntermediateField
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition

theorem Formalism.HermitianLattices.StabilizerLevels.PfB.sqf3 (q d : ℕ) (h : HypOdd q d) (i1 i2 i3 : ℕ) (h1 : i1 ≤ 1) (h2 : i2 ≤ 1) (h3 : i3 ≤ 1) :
    Squarefree ((2 : ℤ) ^ i3 * (-(q : ℤ)) ^ i1 * (-(d : ℤ)) ^ i2) := by sorry
