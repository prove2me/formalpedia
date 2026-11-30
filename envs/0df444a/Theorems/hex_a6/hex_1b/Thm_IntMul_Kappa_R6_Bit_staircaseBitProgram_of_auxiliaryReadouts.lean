-- Prove2me | Theorems.hex_a6.hex_1b.Thm_IntMul_Kappa_R6_Bit_staircaseBitProgram_of_auxiliaryReadouts
-- name    : IntMul.Kappa.R6.Bit.staircaseBitProgram_of_auxiliaryReadouts
-- status  : Open
-- author  : @scuba8684
-- created : 2026-11-29T23:35:47.433471+00:00
-- url     : https://prove2.me/theorems/a61b80a4-7cff-5781-9768-58e0e6abd721
-- title:
--   Rational Bruhat and execution certificate for the staircase round-seven witness with deferred readouts
-- statement:
--   Given the certified readouts of the staircase round-seven witness with deferred readouts, construct its width-529 bit program with valid runs, lower triangular rational edge factors with nonzero diagonals, and correct formal execution at every power of a sufficiently large prime. Its width moments must agree with the published witness histogram.
-- source:
--   S. Jain, integer-mult-kappa, round seven (deferred readouts), https://github.com/Swapnil-jain/integer-mult-kappa; interface from xuanji's round-six development.

import Definitions.hex_cc.hex_ca.Def_IntMul_Kappa_RG_Defs
import Definitions.hex_5b.hex_d6.Def_IntMul_KappaJainData
import Theorems.hex_cd.hex_9d.Thm_IntMul_Kappa_DeferredReadout_Staircase_auxiliaryReadouts
open IntMul.Kappa IntMul.Kappa.R6.Bit IntMul.Kappa.DeferredReadout

theorem IntMul.Kappa.R6.Bit.staircaseBitProgram_of_auxiliaryReadouts
    (readouts : ∀ t : Fin 1771, (∀ U ∈ Staircase.framesAt t, IsCompl U (gramForm.orthogonal U)) ∧
      (readoutEdges (Staircase.framesAt t) (targetDirection t)).Pairwise
        (fun earlier later => later * earlier = earlier)) :
    ∃ (T q₀ : ℕ) (C : QHNet (ZMod 2) 108516254 T 529), C.RunsOK ∧
      (∀ e ∈ C.edges,
        (∀ i j, i < j → e.E₁ i j = 0 ∧ e.E₂ i j = 0) ∧
        (∀ i, e.E₁ i i ≠ 0 ∧ e.E₂ i i ≠ 0)) ∧
      (∀ q, q.Prime → q₀ < q → ∀ f, C.FormalOK (q ^ f)) ∧
      (∀ τ : ℝ, 0 < τ → τ ≤ 1 →
        histMoment C.hist 529 τ = histMoment IntMul.Kappa.Jain.bitR7 529 τ) := by sorry
