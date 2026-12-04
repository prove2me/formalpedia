-- Prove2me | Theorems.hex_4d.hex_55.Thm_GlobalTheory_CompanionTheory_IwJac_sum_diagPairs_toNat
-- name    : GlobalTheory.CompanionTheory.IwJac.sum_diagPairs_toNat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:23:55.425368+00:00
-- url     : https://prove2.me/theorems/4d55bcc7-d2ba-5e0a-ba26-2378c66a584f
-- title:
--   Iw Jac: sum diag Pairs to Nat
-- statement:
--   The Iw Jac construction uses the sum diag Pairs to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumDiagPairsToNatEqWeightedSum.lean#L53-L64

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

theorem GlobalTheory.CompanionTheory.IwJac.sum_diagPairs_toNat (n : ℕ) (x : Fin n → ℤ) (hx : StrictAnti x) :
    ((∑ d ∈ Finset.range n, ∑ p ∈ diagPairs n d, (x p.1 - x p.2).toNat : ℕ) : ℤ) =
      ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℕ)) * x i := by sorry
