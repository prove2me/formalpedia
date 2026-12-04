-- Prove2me | Theorems.hex_76.hex_63.Thm_GlobalTheory_CompanionTheory_LatLevel_dB_sigmaB
-- name    : GlobalTheory.CompanionTheory.LatLevel.dB_sigmaB
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:24.402371+00:00
-- url     : https://prove2.me/theorems/7663a291-47a1-5365-aba7-d695042a3399
-- title:
--   Lat Level: d B sigma B
-- statement:
--   The Lat Level construction uses the d B sigma B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionGaloisB.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionGaloisB.lean#L8-L16

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_d9.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevel

theorem GlobalTheory.CompanionTheory.LatLevel.dB_sigmaB {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
    (h : LevHyp l K M) : ∀ m g b, (levSys h).dB m (((levSys h).L (m + 1)).σB g b) =
      ((levSys h).L m).σB g ((levSys h).dB m b) := by sorry
