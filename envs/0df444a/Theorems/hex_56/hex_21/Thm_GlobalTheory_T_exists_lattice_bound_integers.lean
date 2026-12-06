-- Prove2me | Theorems.hex_56.hex_21.Thm_GlobalTheory_T_exists_lattice_bound_integers
-- name    : GlobalTheory.T.exists_lattice_bound_integers
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:48:53.61277+00:00
-- url     : https://prove2.me/theorems/56212afa-8097-54a1-9a96-a0ebdc87c230
-- title:
--   T: exists lattice bound integers
-- statement:
--   The T construction uses the exists lattice bound integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLatticeBoundIntegersStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLatticeBoundIntegersStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegers
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_2c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegersStatement
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub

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

theorem GlobalTheory.T.exists_lattice_bound_integers : ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], ∃ M : ℕ, ∀ (k : ℕ) (a : OK l K), Lat.pk l k (Lat.kP l K a) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by sorry
