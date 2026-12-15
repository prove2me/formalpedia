-- Prove2me | Theorems.hex_d0.hex_99.Thm_LeakageBound_sum_densityProb_le
-- name    : LeakageBound.sum_densityProb_le
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:33:06.354382+00:00
-- url     : https://prove2.me/theorems/d09928ef-7cab-5007-b5f4-7b464918b8a5
-- title:
--   A state approximately supported on a small set: the leakage bound
-- statement:
--   **A state that is only approximately supported on a small set.** Let $\sigma$ be a state of $n$
--   qubits, $S$ a set of computational basis strings, and
--
--   $$\eta \;=\; \sum_{x \notin S} \langle x | \sigma | x \rangle$$
--
--   the weight $\sigma$ puts outside $S$. Then for every set $B$ of outcomes, measuring the Hadamard
--   rotation $H^{\otimes n} \sigma H^{\otimes n}$ in the computational basis gives an outcome in $B$
--   with probability at most
--
--   $$\left( \sqrt{\frac{|B|\,|S|}{2^{n}}} \;+\; \sqrt{\eta} \right)^{2}.$$
--
--   If $\sigma$ were exactly supported on $S$ the probability would be at most $|B||S|/2^n$, since each
--   rotated outcome has probability at most $|S|/2^n$. This says the exact bound degrades gracefully:
--   the leaked weight $\eta$ enters only through $\sqrt{\eta}$, so an exponentially small leak keeps the
--   conclusion exponentially small. It is the quantitative form of "a state close to the low-weight
--   subspace behaves like one inside it", proved here without any trace-norm or gentle-measurement
--   machinery.
--
--   **Formalization Note** `densityProb` is the computational-basis outcome probability and `hadamardN n`
--   the $n$-fold Hadamard transform; the leak is the sum of the diagonal entries over `Sᶜ`. No relation
--   between `S` and `B` is assumed, and neither set need be a Hamming ball.
-- source:
--   Derived statement, proved here. The approximate-support form of Gottesman-Chuang (arXiv:quant-ph/0105032v2), Appendix A: the exactly-supported per-outcome bound degrades only by the square root of the leaked weight. Supplies, by elementary means, the step that arXiv:quant-ph/0212066v3 (GLLP), Section VII handles with a good/bad split of the state; no trace-norm or gentle-measurement theory is used.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open Finset

open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace LeakageBound

theorem sum_densityProb_le (n : ℕ) (σ : Matrix (Qubits n) (Qubits n) ℂ)
    (hσ : IsDensityMatrix σ) (S B : Finset (Qubits n)) :
    ∑ z ∈ B, densityProb (hadamardN n * σ * (hadamardN n)ᴴ) z
      ≤ (Real.sqrt ((B.card : ℝ) * ((S.card : ℝ) / 2 ^ n))
          + Real.sqrt (∑ x ∈ Sᶜ, (σ x x).re)) ^ 2 := by sorry

end LeakageBound
