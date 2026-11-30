-- Prove2me | Theorems.hex_51.hex_15.Thm_GlobalTheory_Mean4_NearWall_offWall_abs
-- name    : GlobalTheory.Mean4.NearWall.offWall_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:44:36.919063+00:00
-- url     : https://prove2.me/theorems/5115b0ba-93c6-5651-9bbc-c925f2118ca6
-- title:
--   Near Wall: off Wall abs
-- statement:
--   The Near Wall construction uses the off Wall abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WallSmallnessOfDegrees.lean#L85-L90

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_27.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqDiscriminantMultipleStatement
import Definitions.hex_3b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WallSmallnessOfDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4 GlobalTheory.Mean4.NearWall
variable {D : D7} (Y : ShimX D.what₂.Tau)

theorem GlobalTheory.Mean4.NearWall.offWall_abs (τ₀ : D.what₂.Tau) (t c₀ : ℝ) (ht : 0 ≤ t) (u : Wt Y)
    (hu : u ∈ wallSet (N := Y.N) Y.j τ₀ c₀) (τ : D.what₂.Tau) (i : Fin Y.N) :
    |offWall Y τ₀ t u τ i| ≤ 1 / 2 + 2 * t := by sorry
