-- Prove2me | Theorems.hex_d3.hex_ff.Thm_GlobalTheory_T_graded_splitting_over_lattice_base
-- name    : GlobalTheory.T.graded_splitting_over_lattice_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:28.390951+00:00
-- url     : https://prove2.me/theorems/d3ff14d9-d82b-5478-bdf1-9fb6fcb0955a
-- title:
--   T: graded splitting over lattice base
-- statement:
--   The T construction uses the graded splitting over lattice base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBaseStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBaseStatement.lean#L8-L10

import Mathlib
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_dc.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_splitting_over_lattice_base : ∀ {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {I : Ideal A}
    (γ : DividedPowers I) (l m : ℕ), (∀ a : O, a ≠ 0 → ∃ k : ℕ, a ∣ (l : O) ^ k) → LatBase γ l m → Nonempty (GrSplit O γ m) := by sorry
