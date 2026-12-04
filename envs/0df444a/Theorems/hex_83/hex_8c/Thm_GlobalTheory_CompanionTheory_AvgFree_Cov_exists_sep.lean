-- Prove2me | Theorems.hex_83.hex_8c.Thm_GlobalTheory_CompanionTheory_AvgFree_Cov_exists_sep
-- name    : GlobalTheory.CompanionTheory.AvgFree.Cov.exists_sep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:08:35.491478+00:00
-- url     : https://prove2.me/theorems/838c08f7-4964-5dcd-9471-a0bfc8ac8b84
-- title:
--   Cov: exists sep
-- statement:
--   The Cov construction uses the exists sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeCharacterIntegral.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLatticeCharacterIntegral.lean#L12-L15

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_94.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_Imports
import Definitions.hex_db.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeCharacterIntegral
import Theorems.hex_ea.hex_e7.Thm_UpperTheory_Reformulated_B_P6_r08a_GlobalTheory_CompanionTheory_AvgFree_Cov_exists_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Cov

theorem GlobalTheory.CompanionTheory.AvgFree.Cov.exists_sep {K : Type} [AddCommGroup K] (H : AddSubgroup K) (T : Finset K) :
    ∃ Rep : Finset K, Rep ⊆ T ∧ (∀ x ∈ T, ∃ r ∈ Rep, x - r ∈ H) ∧
      ∀ r ∈ Rep, ∀ r' ∈ Rep, r - r' ∈ H → r = r' := by sorry
