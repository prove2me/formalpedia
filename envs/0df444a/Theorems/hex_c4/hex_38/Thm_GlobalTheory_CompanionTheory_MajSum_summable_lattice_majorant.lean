-- Prove2me | Theorems.hex_c4.hex_38.Thm_GlobalTheory_CompanionTheory_MajSum_summable_lattice_majorant
-- name    : GlobalTheory.CompanionTheory.MajSum.summable_lattice_majorant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:51:32.637438+00:00
-- url     : https://prove2.me/theorems/c438cc6a-6475-4c9a-b5be-014c8920b731
-- title:
--   Maj Sum: summable lattice majorant
-- statement:
--   The Maj Sum construction uses the summable lattice majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L78-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableLatticeWeightThree.lean#L78-L133

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum

theorem GlobalTheory.CompanionTheory.MajSum.summable_lattice_majorant :
    ∀ M : ℕ, 0 < M → Summable (fun p : ℚ × ℚ × ℚ =>
      if ((M : ℚ) * p.1).den = 1 ∧ ((M : ℚ) * p.2.1).den = 1 ∧ ((M : ℚ) * p.2.2).den = 1 then
        ((1 + |(p.1 : ℝ)| + |(p.2.1 : ℝ)|) ^ 3 * (1 + |(p.2.2 : ℝ)|) ^ 2)⁻¹ else (0 : ℝ)) := by sorry
