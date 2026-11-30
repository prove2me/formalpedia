-- Prove2me | Theorems.hex_6f.hex_8d.Thm_GlobalTheory_CompanionTheory_LieStable_hasDerivAt_conj_curve
-- name    : GlobalTheory.CompanionTheory.LieStable.hasDerivAt_conj_curve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:02:26.882143+00:00
-- url     : https://prove2.me/theorems/6f8dec2e-a990-5cee-9045-08a815595e4d
-- title:
--   Lie Stable: has Deriv At conj curve
-- statement:
--   The Lie Stable construction uses the has Deriv At conj curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParabolicStabilizerBlockUnit.lean#L13-L23

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_5d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicStabilizerBlockUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LieStable
open scoped Matrix.Norms.Operator
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.LieStable.hasDerivAt_conj_curve (X Y : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp (s • (-X)))
      (X * Y - Y * X) 0 := by sorry
