-- Prove2me | Theorems.hex_6e.hex_75.Thm_GlobalTheory_CompanionTheory_LatLevel_dk_fk
-- name    : GlobalTheory.CompanionTheory.LatLevel.dk_fk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:20:29.63271+00:00
-- url     : https://prove2.me/theorems/6e7548c6-5bc9-5645-89ab-8fd8344d8d4d
-- title:
--   Lat Level: dk fk
-- statement:
--   The Lat Level construction uses the dk fk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSubReductionMem.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSubReductionMem.lean#L9-L12

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_26.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSubReductionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatLevel

theorem GlobalTheory.CompanionTheory.LatLevel.dk_fk (l : ℕ) [Fact l.Prime] (k : ℕ) (w : Ainf l) :
    Lat.dk l k (Lat.fk l (k + 1) w) = Lat.fk l k w := by sorry
