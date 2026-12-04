-- Prove2me | Theorems.hex_82.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_LatLevel_levSys_dA__A_ddc6ee2258a9
-- name    : P2M_GlobalTheory_CompanionTheory_LatLevel_levSys_dA__A_ddc6ee2258a9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:44.14719+00:00
-- url     : https://prove2.me/theorems/82d18c54-c8ac-585f-9880-edd017e7d2de
-- title:
--   P2 M Global Theory Companion Theory Lat Level lev Sys d A  A ddc6ee2258a9: P2 M Global Theory Companion Theory Lat Level lev Sys d A  A ddc6ee2258a9
-- statement:
--   The P2 M Global Theory Companion Theory Lat Level lev Sys d A  A ddc6ee2258a9 construction uses the P2 M Global Theory Companion Theory Lat Level lev Sys d A  A ddc6ee2258a9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionGaloisA.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionGaloisA.lean#L19-L24

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_bc.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionGaloisA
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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevel

theorem P2M_GlobalTheory_CompanionTheory_LatLevel_levSys_dA__A_ddc6ee2258a9 {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}
    (h : LevHyp l K M) : ∀ m g a,
    (levSys h).dA m (((levSys h).L (m + 1)).σA g a) = ((levSys h).L m).σA g ((levSys h).dA m a) := by sorry

alias «GlobalTheory».«CompanionTheory».«LatLevel».«levSys_dA_σA» := P2M_GlobalTheory_CompanionTheory_LatLevel_levSys_dA__A_ddc6ee2258a9
