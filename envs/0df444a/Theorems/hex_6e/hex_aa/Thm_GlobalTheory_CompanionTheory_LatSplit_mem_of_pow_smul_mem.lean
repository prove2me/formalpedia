-- Prove2me | Theorems.hex_6e.hex_aa.Thm_GlobalTheory_CompanionTheory_LatSplit_mem_of_pow_smul_mem
-- name    : GlobalTheory.CompanionTheory.LatSplit.mem_of_pow_smul_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:48:04.436153+00:00
-- url     : https://prove2.me/theorems/6eaa727c-de38-599d-b337-12e6325dfcf9
-- title:
--   Lat Split: mem of pow smul mem
-- statement:
--   The Lat Split construction uses the mem of pow smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedSplittingOverLatticeBase.lean#L13-L20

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
variable {O M M' : Type} [CommRing O] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']

theorem GlobalTheory.CompanionTheory.LatSplit.mem_of_pow_smul_mem (c : O) (W : Submodule O M) (h2 : ∀ x : M, c • x ∈ W → x ∈ W) (k : ℕ) (x : M)
    (h : c ^ k • x ∈ W) : x ∈ W := by sorry
