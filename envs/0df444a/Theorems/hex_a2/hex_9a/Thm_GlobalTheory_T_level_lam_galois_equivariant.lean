-- Prove2me | Theorems.hex_a2.hex_9a.Thm_GlobalTheory_T_level_lam_galois_equivariant
-- name    : GlobalTheory.T.level_lam_galois_equivariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:38:02.094608+00:00
-- url     : https://prove2.me/theorems/a29ab65c-542a-5d9c-aa72-36e0de7512c7
-- title:
--   T: level lam galois equivariant
-- statement:
--   The T construction uses the level lam galois equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelLamGaloisEquivariantStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelLamGaloisEquivariantStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9d.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariant
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_95.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelLamGaloisEquivariantStatement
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

theorem GlobalTheory.T.level_lam_galois_equivariant : ∀ {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ), ∀ g c, (lev h k).σA g ((lev h k).lam c) = (lev h k).lam ((per l K).σA g c) := by sorry
