-- Prove2me | Theorems.hex_91.hex_2f.Thm_GlobalTheory_CompanionTheory_LatLevel_dk_dpE
-- name    : GlobalTheory.CompanionTheory.LatLevel.dk_dpE
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:21:21.037505+00:00
-- url     : https://prove2.me/theorems/912f2c29-74f7-5fb2-9da6-242a681bea58
-- title:
--   Lat Level: dk dp E
-- statement:
--   The Lat Level construction uses the dk dp E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSubReductionMem.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeSubReductionMem.lean#L14-L16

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

theorem GlobalTheory.CompanionTheory.LatLevel.dk_dpE (l : ℕ) [Fact l.Prime] (M k i : ℕ) :
    Lat.dk l k (Lat.dpE (Lat.fk l (k + 1)) (xi0 l) l M i) = Lat.dpE (Lat.fk l k) (xi0 l) l M i := by sorry
