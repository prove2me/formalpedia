-- Prove2me | Theorems.hex_b0.hex_51.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_exp_series
-- name    : GlobalTheory.CompanionTheory.ThTot.EucT.exp_series
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:59.585135+00:00
-- url     : https://prove2.me/theorems/b0513b63-9bfe-5c1f-ae8d-4c4363a646c5
-- title:
--   Euc T: exp series
-- statement:
--   The Euc T construction uses the exp series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EuclideanTotal.lean#L122-L127

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.CompanionTheory.ThTot.EucT.exp_series (x : ℂ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, x ^ n / (n.factorial : ℂ)) atTop (𝓝 (Complex.exp x)) := by sorry
