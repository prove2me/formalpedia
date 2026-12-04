-- Prove2me | Theorems.hex_a8.hex_4e.Thm_GlobalTheory_CompanionTheory_LatSigDP_sigA_isDPMorphism
-- name    : GlobalTheory.CompanionTheory.LatSigDP.sigA_isDPMorphism
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:21:50.914001+00:00
-- url     : https://prove2.me/theorems/a84e7392-d3fc-5528-ac4c-019b5bbb2fe4
-- title:
--   Lat Sig DP: sig A is DPMorphism
-- statement:
--   The Lat Sig DP construction uses the sig A is DPMorphism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisIsDPMorphism.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelGaloisIsDPMorphism.lean#L29-L33

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_df.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistFrobeniusFiltrationCompat
import Definitions.hex_c1.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsDPMorphismOfCompat
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelGaloisIsDPMorphism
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatSigDP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ}

theorem GlobalTheory.CompanionTheory.LatSigDP.sigA_isDPMorphism (h : LevHyp l K M) (k : ℕ) (g : K.fixingSubgroup) :
    IsDPMorphism (lev h k).γ (lev h k).γ ((lev h k).σA g) := by sorry
