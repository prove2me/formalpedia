-- Prove2me | Theorems.hex_5e.hex_61.Thm_GlobalTheory_T_sum_diag_pairs_toNat_eq_weighted_sum
-- name    : GlobalTheory.T.sum_diag_pairs_toNat_eq_weighted_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:38:14.230052+00:00
-- url     : https://prove2.me/theorems/5e61a57b-2d69-5f5b-a223-ef9f727e7db8
-- title:
--   T: sum diag pairs to Nat eq weighted sum
-- statement:
--   The T construction uses the sum diag pairs to Nat eq weighted sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSum
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_b7.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSumStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_diag_pairs_toNat_eq_weighted_sum : ∀ (n : ℕ) (x : Fin n → ℤ), StrictAnti x → ((∑ d ∈ Finset.range n, ∑ p ∈ diagPairs n d, (x p.1 - x p.2).toNat : ℕ) : ℤ) = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i := by sorry
