-- Prove2me | Theorems.hex_a0.hex_39.Thm_GlobalTheory_CompanionTheory_LcSp_sum_teich
-- name    : GlobalTheory.CompanionTheory.LcSp.sum_teich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:08.064143+00:00
-- url     : https://prove2.me/theorems/a039aed7-805f-59a9-a19f-5ffb0ec1ac04
-- title:
--   Lc Sp: sum teich
-- statement:
--   The Lc Sp construction uses the sum teich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoeffIterateVerschiebung.lean#L73-L78

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeffIterateVerschiebung
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LcSp
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ)

theorem GlobalTheory.CompanionTheory.LcSp.sum_teich {ι : Type} [Fintype ι] (e : ι → A.A) (he : CompleteOrthogonalIdempotents e) :
    ∑ i, WittVector.teichmuller l (e i) = (1 : A.W) := by sorry
