-- Prove2me | Theorems.hex_68.hex_51.Thm_GlobalTheory_CompanionTheory_LcNatProof_sum_toAcr_teichmuller
-- name    : GlobalTheory.CompanionTheory.LcNatProof.sum_toAcr_teichmuller
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:44:54.452325+00:00
-- url     : https://prove2.me/theorems/6851c57b-9d57-58a8-805d-84e982345b86
-- title:
--   Lc Nat Proof: sum to Acr teichmuller
-- statement:
--   The Lc Nat Proof construction uses the sum to Acr teichmuller property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumToAcrTeichmuller.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumToAcrTeichmuller.lean#L26-L48

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumToAcrTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcNatProof
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LcNatProof.sum_toAcr_teichmuller (A : PAlg l) {ι : Type} [Fintype ι] {e : ι → A.A}
    (he : CompleteOrthogonalIdempotents e) (n : ℕ) :
    ∑ a, A.toAcr n (WittVector.teichmuller l (e a)) = 1 := by sorry
