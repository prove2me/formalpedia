-- Prove2me | Theorems.hex_94.hex_15.Thm_GlobalTheory_CompanionTheory_LatC_levSys_ddp
-- name    : GlobalTheory.CompanionTheory.LatC.levSys_ddp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:00.151969+00:00
-- url     : https://prove2.me/theorems/9415bf5f-7470-514d-906b-f31281cd1e8f
-- title:
--   Lat C: lev Sys ddp
-- statement:
--   The Lat C construction uses the lev Sys ddp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionIsDPMorphism.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSystemTransitionIsDPMorphism.lean#L49-L52

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_50.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSystemTransitionIsDPMorphism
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LatC.levSys_ddp {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (m : ℕ) :
    IsDPMorphism ((levSys h).L (m + 1)).γ ((levSys h).L m).γ ((levSys h).dA m) := by sorry
