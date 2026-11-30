-- Prove2me | Theorems.hex_cd.hex_eb.Thm_GlobalTheory_CompanionTheory_LatDP_inv_fact_smul_dpE_pow
-- name    : GlobalTheory.CompanionTheory.LatDP.inv_fact_smul_dpE_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:13.33313+00:00
-- url     : https://prove2.me/theorems/cdebdc9e-e100-59d7-a0bb-8c6b3026d896
-- title:
--   Lat DP: inv fact smul dp E pow
-- statement:
--   The Lat DP construction uses the inv fact smul dp E pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeDpowClosedOfHyp.lean#L35-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeDpowClosedOfHyp.lean#L35-L49

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_1c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeIdealIffSumStatement
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeDpowClosedOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatDP
variable {B : Type} [CommRing B] [Algebra ℚ B]
variable {W : Type} [CommRing W] (f : W →+* B) (ξ : W) (l M : ℕ)

theorem GlobalTheory.CompanionTheory.LatDP.inv_fact_smul_dpE_pow (j k : ℕ) (hj : j ≠ 0) :
    ((k.factorial : ℚ))⁻¹ • Lat.dpE f ξ l M j ^ k =
      ((k.uniformBell j : ℕ) : B) * Lat.dpE f ξ l M (k * j) := by sorry
