-- Prove2me | Theorems.hex_7b.hex_43.Thm_GlobalTheory_CompanionTheory_EpsRootProof_untilt_iterate_symm_epsilon
-- name    : GlobalTheory.CompanionTheory.EpsRootProof.untilt_iterate_symm_epsilon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:46.350595+00:00
-- url     : https://prove2.me/theorems/7b438c70-f02b-5a81-badc-bd5b22ee2cd3
-- title:
--   Eps Root Proof: untilt iterate symm epsilon
-- statement:
--   The Eps Root Proof construction uses the untilt iterate symm epsilon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltIterateSymmEpsilon.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UntiltIterateSymmEpsilon.lean#L30-L32

import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_cd.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltIterateSymmEpsilon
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsRootProof
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.CompanionTheory.EpsRootProof.untilt_iterate_symm_epsilon (n : ℕ) :
    PreTilt.untilt (((_root_.frobeniusEquiv (Ob l) l).symm^[n]) (epsilon l)) = rootSeqInt l n := by sorry
