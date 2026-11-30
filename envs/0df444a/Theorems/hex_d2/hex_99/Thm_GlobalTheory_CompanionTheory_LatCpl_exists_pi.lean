-- Prove2me | Theorems.hex_d2.hex_99.Thm_GlobalTheory_CompanionTheory_LatCpl_exists_pi
-- name    : GlobalTheory.CompanionTheory.LatCpl.exists_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:25.989216+00:00
-- url     : https://prove2.me/theorems/d2990c2e-1b07-56fc-a2a2-a958ec49b9b2
-- title:
--   Lat Cpl: exists pi
-- statement:
--   The Lat Cpl construction uses the exists pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIsAdicComplete.lean#L60-L85

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl

theorem GlobalTheory.CompanionTheory.LatCpl.exists_pi {P V Q : Type*} [AddCommGroup P] [AddCommGroup V] [AddCommGroup Q] (K : AddSubgroup P)
    (g : V →+ P) (mk : V →+ Q) (hmk : Function.Surjective mk) (h1 : ∀ x, ∃ w, x - g w ∈ K)
    (h2 : ∀ w, g w ∈ K ↔ mk w = 0) :
    ∃ π : P →+ Q, Function.Surjective π ∧ ∀ x, π x = 0 ↔ x ∈ K := by sorry
