-- Prove2me | Theorems.hex_b7.hex_72.Thm_GlobalTheory_CompanionTheory_LatC_lev_toB_ker
-- name    : GlobalTheory.CompanionTheory.LatC.lev_toB_ker
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:46.162626+00:00
-- url     : https://prove2.me/theorems/b772f5cc-23c1-5460-bd76-ed33b0ae88a9
-- title:
--   Lat C: lev to B ker
-- statement:
--   The Lat C construction uses the lev to B ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBEqZeroIffTPowDvd.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelToBEqZeroIffTPowDvd.lean#L7-L38

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_10.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelToBEqZeroIffTPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatC

theorem GlobalTheory.CompanionTheory.LatC.lev_toB_ker {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : ℕ} (h : LevHyp l K M) (k : ℕ) :
    ∀ x : (per l K).P, (lev h k).toB x = 0 ↔ ∃ y : (per l K).P, (x : (per l K).B) = (per l K).tB ^ k * y := by sorry
