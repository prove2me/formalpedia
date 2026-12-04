-- Prove2me | Theorems.hex_85.hex_41.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_exp_bound
-- name    : GlobalTheory.CompanionTheory.ThTot.EucT.exp_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:19:41.49294+00:00
-- url     : https://prove2.me/theorems/8541b02d-c2e0-568f-b0ef-6909356093dd
-- title:
--   Euc T: exp bound
-- statement:
--   The Euc T construction uses the exp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L13-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L13-L33

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem GlobalTheory.CompanionTheory.ThTot.EucT.exp_bound (a b : ℝ) (ha : 0 < a) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (b * r - a * r ^ 2) ≤
      ((n.factorial : ℝ) * Real.exp (1 + (1 + b) ^ 2 / (4 * a))) * (1 + r) ^ (-(n : ℝ)) := by sorry
