-- Prove2me | Theorems.hex_a1.hex_c8.Thm_GlobalTheory_CompanionTheory_FEquiProof_twAcr_lcA
-- name    : GlobalTheory.CompanionTheory.FEquiProof.twAcr_lcA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T20:38:38.379821+00:00
-- url     : https://prove2.me/theorems/a1c884f1-5cd1-5a01-92b7-919544915d8e
-- title:
--   FEqui Proof: tw Acr lc A
-- statement:
--   The FEqui Proof construction uses the tw Acr lc A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullPullOfPullC.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullPullOfPullC.lean#L35-L39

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

theorem GlobalTheory.CompanionTheory.FEquiProof.twAcr_lcA (hN : LcNat) (H : RIn l) (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (hA : A.IsTest) (n : ℕ)
    (f : LocallyConstant (SU (PAlg.tw σ A)) (ZMod (l ^ n))) :
    PAlg.twAcr σ A n (lcA (PAlg.tw σ A) n f) =
      lcA A n (lcRes (l ^ n) (Spec.map (CommRingCat.ofHom (twUg σ A))) f) := by sorry
