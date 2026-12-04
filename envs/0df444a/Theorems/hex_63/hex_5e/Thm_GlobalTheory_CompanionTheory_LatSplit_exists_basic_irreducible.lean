-- Prove2me | Theorems.hex_63.hex_5e.Thm_GlobalTheory_CompanionTheory_LatSplit_exists_basic_irreducible
-- name    : GlobalTheory.CompanionTheory.LatSplit.exists_basic_irreducible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:36:27.823651+00:00
-- url     : https://prove2.me/theorems/635e2707-07dc-5bd3-8309-0406f0061e81
-- title:
--   Lat Split: exists basic irreducible
-- statement:
--   The Lat Split construction uses the exists basic irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L113-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L113-L209

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSplit
variable {O N : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup N] [Module O N]

theorem GlobalTheory.CompanionTheory.LatSplit.exists_basic_irreducible (ϖ : O) (hϖ : Irreducible ϖ)
    (ht : ∀ (a : O) (n : N), a ≠ 0 → a • n = 0 → n = 0) :
    ∃ P : Submodule O N, Module.Free O P ∧ (∀ n, ∃ p ∈ P, ∃ z, n = p + ϖ • z) ∧
      ∀ n, ϖ • n ∈ P → n ∈ P := by sorry
