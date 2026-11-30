-- Prove2me | Theorems.hex_b6.hex_06.Thm_OnlineCarpoolingLei_Oblivious_paperAlg_tail
-- name    : OnlineCarpoolingLei.Oblivious.paperAlg_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:42:34.913409+00:00
-- url     : https://prove2.me/theorems/b606ff7f-d9c0-54b7-9e74-18497dbbbc64
-- title:
--   Tail bound (1.3) for the algorithm of §3.2
-- statement:
--   Fix $n\ge2$, an input sequence of edges $e_1,e_2,\dots$ on $[n]$ chosen in advance, a horizon $T\ge1$ and an integer $D\ge300$. Run the algorithm of §3.2 with independent tape variables $U_1,U_2,\dots$, each uniform on $[0,1)$, and let $M_T=\max_{0\le t\le T}\|d_t\|_\infty$ be the largest discrepancy over the first $T$ steps. Then
--
--   $$\mathbb P(M_T\ge D)\le 12\,T\exp\Big[-\Big(\frac D{40}\Big)^3\Big].$$
--
--   This is inequality (1.3) of Theorem 1.2 for the specific algorithm of Section 3; the high-probability form (1.4) follows from it by choosing $D$.
--
--   **Formalization Note** The probability space is arbitrary, carrying a uniform tape `U` (`IsUniformTape`); the event is measured by the outer measure `P`, so no measurability of the event is assumed.
-- source:
--   Yuhao Lei, Online carpooling against an oblivious adversary, STOC 2027 submission #416, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/416.pdf, Theorem 1.2, inequality (1.3) (p.3), proof on p.9

import Mathlib
import Definitions.hex_c6.hex_af.Def_OnlineCarpoolingLei_Oblivious_Algorithm

open MeasureTheory ProbabilityTheory

namespace OnlineCarpoolingLei.Oblivious

/-- (1.3) for the algorithm of §3.2: for every input fixed in advance, every `T ≥ 1` and every
integer `D ≥ 300`, `P(M_T ≥ D) ≤ 12T exp[−(D/40)³]`. -/
theorem paperAlg_tail (n : ℕ) (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (hU : IsUniformTape P U) (E : ℕ → Edge n)
    (T : ℕ) (hT : 1 ≤ T) (D : ℕ) (hD : 300 ≤ D) :
    P {ω | D ≤ maxDisc ((paperAlg n).disc E fun t => U t ω) T} ≤
      ENNReal.ofReal (12 * T * Real.exp (-((D : ℝ) / 40) ^ 3)) := by sorry

end OnlineCarpoolingLei.Oblivious
