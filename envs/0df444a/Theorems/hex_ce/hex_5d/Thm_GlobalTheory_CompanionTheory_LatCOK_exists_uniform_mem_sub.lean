-- Prove2me | Theorems.hex_ce.hex_5d.Thm_GlobalTheory_CompanionTheory_LatCOK_exists_uniform_mem_sub
-- name    : GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:37:12.057074+00:00
-- url     : https://prove2.me/theorems/ce5dfd12-db62-5ab6-a6ba-382b4a597cea
-- title:
--   Lat COK: exists uniform mem sub
-- statement:
--   The Lat COK construction uses the exists uniform mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLatticeBoundIntegers.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsLatticeBoundIntegers.lean#L11-L32

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_46.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBoundStatement
import Definitions.hex_1f.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetGenerators
import Definitions.hex_55.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PadicIntMemSub
import Definitions.hex_d0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticeBoundIntegers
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCOK

theorem GlobalTheory.CompanionTheory.LatCOK.exists_uniform_mem_sub : ∀ (l : ℕ) [Fact l.Prime]
    (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K],
    ∃ M : ℕ, ∀ (k : ℕ) (a : OK l K),
      Lat.pk l k (Lat.kP l K a) ∈ Lat.sub (Lat.fk l k) (xi0 l) l M := by sorry
