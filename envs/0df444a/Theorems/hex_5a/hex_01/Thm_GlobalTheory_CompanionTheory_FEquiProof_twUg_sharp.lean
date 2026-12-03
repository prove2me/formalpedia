-- Prove2me | Theorems.hex_5a.hex_01.Thm_GlobalTheory_CompanionTheory_FEquiProof_twUg_sharp
-- name    : GlobalTheory.CompanionTheory.FEquiProof.twUg_sharp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:38:37.072137+00:00
-- url     : https://prove2.me/theorems/5a017e62-00f6-5227-a5f1-df30dc4379b9
-- title:
--   FEqui Proof: tw Ug sharp
-- statement:
--   The FEqui Proof construction uses the tw Ug sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullPullOfPullC.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullPullOfPullC.lean#L27-L33

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullPullOfPullC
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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FEquiProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.FEquiProof.twUg_sharp (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (e : (PAlg.tw σ A).A) :
    twUg σ A (algebraMap (PAlg.tw σ A).U (PAlg.tw σ A).Ug ((PAlg.tw σ A).sharp e)) =
      algebraMap A.U A.Ug (A.sharp (PAlg.twId σ A e)) := by sorry
