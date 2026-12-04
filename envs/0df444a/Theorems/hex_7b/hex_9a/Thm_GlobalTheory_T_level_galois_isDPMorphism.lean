-- Prove2me | Theorems.hex_7b.hex_9a.Thm_GlobalTheory_T_level_galois_isDPMorphism
-- name    : GlobalTheory.T.level_galois_isDPMorphism
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:10.99209+00:00
-- url     : https://prove2.me/theorems/7b9a668a-3d35-5de5-8509-2edd807d6784
-- title:
--   T: level galois is DPMorphism
-- statement:
--   The T construction uses the level galois is DPMorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisIsDPMorphismStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisIsDPMorphismStatement.lean#L6-L7

import Mathlib
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphism
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphismStatement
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

theorem GlobalTheory.T.level_galois_isDPMorphism : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ g, IsDPMorphism (lev h k).γ (lev h k).γ ((lev h k).σA g) := by sorry
