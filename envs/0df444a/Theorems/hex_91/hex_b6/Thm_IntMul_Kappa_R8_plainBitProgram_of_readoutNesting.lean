-- Prove2me | Theorems.hex_91.hex_b6.Thm_IntMul_Kappa_R8_plainBitProgram_of_readoutNesting
-- name    : IntMul.Kappa.R8.plainBitProgram_of_readoutNesting
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-29T23:19:42.019444+00:00
-- url     : https://prove2.me/theorems/91b67b8c-d74f-54f6-8d6e-627cd320ec7f
-- title:
--   Rational Bruhat and execution certificate for the plain round-seven witness with the round-six entrance corner
-- statement:
--   Given the certified readouts of the plain round-seven witness with the round-six entrance corner, construct its width-529 bit program with valid runs, lower triangular rational edge factors with nonzero diagonals, and correct formal execution at every power of a sufficiently large prime. Its width moments must agree with the published witness histogram.
-- source:
--   S. Jain, integer-mult-kappa, https://github.com/Swapnil-jain/integer-mult-kappa/tree/5868dc701a9bec375c9dc5391d992ab3b8c35f3f — README 'Round seven' / 'Round eight' (a_old = round-seven saving of witness 2 with round-six entrance corner; W=104719230, m=529), lean/Round7.lean (bitplainHist), certificates/round7/, independent/deferred-readout/; machine interface shape from Prove2me IntMul.Kappa.R6.Bit.BitNetMomStmtG (Def_IntMul_Kappa_RG_Defs); sister Open node IntMul.Kappa.R6.Bit.bitNetR7_mom (Jain.bitR7, W=108516254); proved template IntMul.Kappa.R6.Bit.NB.bitNetR6_mom_exp; conditional on OpenAI Integer multiplication below n log n (23 Sep 2026) and Colkitt integer-mult-bounds

import Definitions.hex_cc.hex_ca.Def_IntMul_Kappa_RG_Defs
import Definitions.hex_5b.hex_d6.Def_IntMul_KappaJainData
import Theorems.hex_78.hex_2a.Thm_IntMul_Kappa_DeferredReadout_Plain_nesting
open IntMul.Kappa IntMul.Kappa.R6.Bit IntMul.Kappa.DeferredReadout

theorem IntMul.Kappa.R8.plainBitProgram_of_readoutNesting
    (readouts : ∀ t : Fin 1771, (Plain.framesAt t).Pairwise (· ≤ ·)) :
    ∃ (T q₀ : ℕ) (C : QHNet (ZMod 2) 104719230 T 529), C.RunsOK ∧
      (∀ e ∈ C.edges,
        (∀ i j, i < j → e.E₁ i j = 0 ∧ e.E₂ i j = 0) ∧
        (∀ i, e.E₁ i i ≠ 0 ∧ e.E₂ i i ≠ 0)) ∧
      (∀ q, q.Prime → q₀ < q → ∀ f, C.FormalOK (q ^ f)) ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        histMoment C.hist 529 τ = histMoment IntMul.Kappa.Jain.bitR7plain 529 τ) := by sorry
