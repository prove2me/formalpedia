-- Prove2me | Theorems.hex_93.hex_ec.Thm_GlobalTheory_T_level_lattice_base
-- name    : GlobalTheory.T.level_lattice_base
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:40:16.073433+00:00
-- url     : https://prove2.me/theorems/93ec2b46-55d1-5fee-b567-5b41e2e37054
-- title:
--   T: level lattice base
-- statement:
--   The T construction uses the level lattice base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelLatticeBaseStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelLatticeBaseStatement.lean#L6-L7

import Mathlib
import Definitions.hex_89.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBase
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_31.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLatticeBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.level_lattice_base : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), 1 ≤ k → ∀ s, k ≤ s → LatBase (lev h k).γ l s := by sorry
