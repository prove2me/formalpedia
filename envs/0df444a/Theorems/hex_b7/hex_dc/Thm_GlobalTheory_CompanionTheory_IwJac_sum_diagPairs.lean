-- Prove2me | Theorems.hex_b7.hex_dc.Thm_GlobalTheory_CompanionTheory_IwJac_sum_diagPairs
-- name    : GlobalTheory.CompanionTheory.IwJac.sum_diagPairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:22:23.938016+00:00
-- url     : https://prove2.me/theorems/b7dc553a-3025-5f23-8dfd-794378eaf45a
-- title:
--   Iw Jac: sum diag Pairs
-- statement:
--   The Iw Jac construction uses the sum diag Pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L36-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L36-L51

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_f8.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumDiagPairsToNatEqWeightedSum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac

theorem GlobalTheory.CompanionTheory.IwJac.sum_diagPairs (n : ℕ) (f : Fin n × Fin n → ℤ) :
    ∑ d ∈ Finset.range n, ∑ p ∈ diagPairs n d, f p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p := by sorry
