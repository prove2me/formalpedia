-- Prove2me | Theorems.hex_72.hex_54.Thm_GlobalTheory_CompanionTheory_ModelS_Sep_curve_deriv
-- name    : GlobalTheory.CompanionTheory.ModelS.Sep.curve_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:24:00.749386+00:00
-- url     : https://prove2.me/theorems/7254a656-b439-5502-a77e-948900ccf0fc
-- title:
--   Sep: curve deriv
-- statement:
--   The Sep construction uses the curve deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOnUnitaryOfVanishAtOne.lean#L121-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOnUnitaryOfVanishAtOne.lean#L121-L127

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_30.hex_49.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_Imports
import Definitions.hex_ae.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOnUnitaryOfVanishAtOne
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.Sep
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.Sep.curve_deriv (X : Mat n) (hX : Xᴴ = -X) (w : GlobalTheory.CompanionTheory.ModelS.SmF n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => w.1 (NormedSpace.exp ((t : ℂ) • X))) ((AX X w).1 (NormedSpace.exp ((t : ℂ) • X))) t := by sorry
