-- Prove2me | Theorems.hex_bc.hex_d9.Thm_GlobalTheory_T_acris_mem_lattice_sub
-- name    : GlobalTheory.T.acris_mem_lattice_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:37:24.348731+00:00
-- url     : https://prove2.me/theorems/bcd98273-8f82-59d4-97bf-6ae735fbfdee
-- title:
--   T: acris mem lattice sub
-- statement:
--   The T construction uses the acris mem lattice sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSubStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AcrisMemLatticeSubStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSub
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_40.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisMemLatticeSubStatement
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

theorem GlobalTheory.T.acris_mem_lattice_sub : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ) (c : Acris l), Lat.pk l k (ACris.iota ℂ_[l] l c) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by sorry
