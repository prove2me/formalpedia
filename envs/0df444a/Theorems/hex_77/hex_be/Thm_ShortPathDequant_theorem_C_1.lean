-- Prove2me | Theorems.hex_77.hex_be.Thm_ShortPathDequant_theorem_C_1
-- name    : ShortPathDequant.theorem_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:30.029481+00:00
-- url     : https://prove2.me/theorems/77be7a20-e1cc-5526-91f4-868ff24d0dbf
-- title:
--   Generic one-sided reduction over candidate bounds
-- statement:
--   Let $\mathrm{OPT}$ be an unknown target value and $U_R<U_{R-1}<\dots<U_1$ candidate bounds. Let $r^*\in\{1,\dots,R\}$ satisfy $U_r<\mathrm{OPT}$ for $r>r^*$ and $U_{r^*}\ge\mathrm{OPT}$. Stage $r$ runs a randomized routine $\mathrm{SearchBounded}(U_r,\delta)$ with:
--
--   1. **one-sidedness:** if $U_r<\mathrm{OPT}$ it returns NULL on every run; if $U_r\ge\mathrm{OPT}$ it outputs a solution with probability at least $1-\delta$;
--   2. **monotone cost:** its worst-case running time is $T(U_r)$, nonincreasing in $r$.
--
--   Then, with probability at least $1-\delta$, the loop $r=R,R-1,\dots,1$ (halting at the first non-NULL output) halts at stage $r^*$ and outputs a solution. Its total running time up to termination is at most $R\cdot T(U_{r^*})$.
--
--   Invalid guesses fail safely, so trying the most optimistic bounds first costs only a factor $R$.
--
--   Differences from the source:
--   - generalization: O(R · T(U_{r*})) → at most R · T(U_{r*}) (constant 1); reason: the proof gives constant 1; the explicit bound implies the O-bound
--   - encoding: a randomized routine SearchBounded(U, δ) called at stage r → per-stage random outputs Y r (none = NULL) and costs cost r on one probability space, with the one-sidedness and cost hypotheses at each U_r; reason: only the per-stage properties enter the theorem; the loop is descStage/descOutput/descCost
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem C.1, p. 36 (PDF 38)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem C.1** (Generic one-sided reduction over candidate bounds), arXiv:2604.12131v1,
p. 36 (PDF 38).

`OPT` is the unknown target value, `U_R < U_{R−1} < ⋯ < U_1` the candidate bounds, and `r*` the
stage with `U_r < OPT` for `r > r*` and `U_{r*} ≥ OPT`. Stage `r` runs `SearchBounded(U_r, δ)`,
returning `Y r` (`none` = `NULL`) at cost `cost r`, with
1. one-sidedness: if `U_r < OPT` the routine returns `NULL` on every run; if `U_r ≥ OPT` it outputs
   a solution with probability at least `1 − δ`;
2. monotone cost: its worst-case running time is `T(U_r)`, nonincreasing in `r`.
Then with probability at least `1 − δ` the loop `r = R, R − 1, …, 1` (halting at the first
non-`NULL` output) halts at stage `r*`, outputs a solution, and its total running time up to
termination is at most `R · T(U_{r*})` (the paper's `O(·)` with constant `1`). -/
theorem theorem_C_1 {β : Type*} (sol : β → Prop) (OPT : ℝ) (R : ℕ) (U : ℕ → ℝ)
    (hU : ∀ r, 1 ≤ r → r < R → U (r + 1) < U r)
    (rstar : ℕ) (hr1 : 1 ≤ rstar) (hrR : rstar ≤ R)
    (hbelow : ∀ r, rstar < r → r ≤ R → U r < OPT) (hat : OPT ≤ U rstar)
    (δ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → Option β) (cost : ℕ → Ω → ℝ≥0∞) (Tc : ℝ → ℝ≥0∞)
    (hnull : ∀ r, 1 ≤ r → r ≤ R → U r < OPT → ∀ ω, Y r ω = none)
    (hsucc : ∀ r, 1 ≤ r → r ≤ R → OPT ≤ U r →
      1 - δ ≤ P.real {ω | ∃ y, Y r ω = some y ∧ sol y})
    (hcost : ∀ r, 1 ≤ r → r ≤ R → ∀ ω, cost r ω ≤ Tc (U r))
    (hmono : ∀ r r', 1 ≤ r → r ≤ r' → r' ≤ R → Tc (U r') ≤ Tc (U r)) :
    1 - δ ≤ P.real {ω |
      descStage R (fun r => Y r ω) = some rstar ∧
      (∃ y, descOutput R (fun r => Y r ω) = some y ∧ sol y) ∧
      descCost R (fun r => Y r ω) (fun r => cost r ω) ≤ (R : ℝ≥0∞) * Tc (U rstar)} := by sorry

end ShortPathDequant
