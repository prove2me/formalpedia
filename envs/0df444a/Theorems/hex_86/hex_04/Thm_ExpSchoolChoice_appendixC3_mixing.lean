-- Prove2me | Theorems.hex_86.hex_04.Thm_ExpSchoolChoice_appendixC3_mixing
-- name    : ExpSchoolChoice.appendixC3_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:44.324402+00:00
-- url     : https://prove2.me/theorems/86041d5c-0c37-5b55-a2b4-ceecf02847af
-- title:
--   Appendix C.3, mixing probability and attainable truth rates (corrected: printed x(0.30), x(0.50), x(0.90))
-- statement:
--   1. For every $N\ge2$ and $p_d\ne1$: $\tau=\frac1N p_d+\frac{N-1}{N}\big((1-x)\cdot1+x\,p_d\big)$ iff $x=\frac{p_d+(N-1)-N\tau}{(N-1)(1-p_d)}$.
--   2. For every $N\ge2$ and $p_d<1$: $x(\tau)\in[0,1]$ iff $\tau\in\big[\frac{p_d}N+\frac{N-1}N p_d,\ \frac{p_d}N+\frac{N-1}N\cdot1\big]$, and these endpoints are $p_d$ and $1-\frac{1-p_d}N$.
--   3. For $N=18$, $p_d=0.29$: $x(0.30)=1189/1207\approx0.985$, $x(0.50)=829/1207\approx0.687$, $x(0.70)=469/1207\approx0.389$, $x(0.90)=109/1207\approx0.090$ (three decimals, $|\cdot|<0.0005$).
--   4. For $N=18$, $p_d=0.29$ the attainable range is $[0.29,\ 1729/1800]$ with $1729/1800\approx0.9606$, and it contains $0.30, 0.50, 0.70, 0.90$.
--
--   Differences from the source:
--   - correction: x(0.30) ≈ 0.993, x(0.50) ≈ 0.701, x(0.90) ≈ 0.097 → x(0.30) = 1189/1207 ≈ 0.985, x(0.50) = 829/1207 ≈ 0.687, x(0.90) = 109/1207 ≈ 0.090; reason: the paper's own closed form at N = 18, p_d = 0.29 gives these values (x(0.70) ≈ 0.389 agrees); the printed values are not affine in τ (successive gaps 0.292, 0.312, 0.292), so no other N or p_d reproduces them; see DISPROOF.md
--   - generalization: p_d a truth-telling rate (a probability, p_d ∈ [0, 1)) → any real p_d ≠ 1 (part 1) or p_d < 1 (part 2); reason: the algebra holds for every such p_d; it specializes to p_d ∈ [0, 1)
--   - encoding: N students, quotients by N, N − 1 and 1 − p_d → N : ℕ with N ≥ 2, and p_d ≠ 1 / p_d < 1; reason: nondegeneracy: these exclude exactly the cases where the paper's quotients are undefined (N = 1 makes N − 1 = 0)
--   - encoding: ≈ v (printed to three or four decimals) → |value − v| < 0.0005 (resp. 0.00005); reason: rounding to the printed number of decimals
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Appendix C.3, p. 55

import Mathlib
import Definitions.hex_67.hex_2b.Def_ExpSchoolChoice_Calibration

namespace ExpSchoolChoice

/-- **Appendix C.3, mixing probability and attainable truth rates** (corrected: the printed
approximations of `x(0.30)`, `x(0.50)`, `x(0.90)`) (Freer, Klein and Ortega, Experimental School
Choice with Parents, arXiv:2603.24615v1, Appendix C.3, p. 55).
1. For every `N ≥ 2` and `p_d ≠ 1`, the calibration equation
   `τ = (1/N) p_d + ((N−1)/N)((1 − x)·1 + x·p_d)` holds iff
   `x = (p_d + (N−1) − Nτ)/((N−1)(1 − p_d))`.
2. For every `N ≥ 2` and `p_d < 1`: `x(τ) ∈ [0, 1]` iff
   `τ ∈ [p_d/N + ((N−1)/N) p_d, p_d/N + ((N−1)/N)·1]`, and these endpoints equal `p_d` and
   `1 − (1 − p_d)/N`.
3. For `N = 18`, `p_d = 0.29`: `x(0.30) = 1189/1207 ≈ 0.985`, `x(0.50) = 829/1207 ≈ 0.687`,
   `x(0.70) = 469/1207 ≈ 0.389`, `x(0.90) = 109/1207 ≈ 0.090` (to three decimals; the paper
   prints `0.993`, `0.701`, `0.389`, `0.097`).
4. For `N = 18`, `p_d = 0.29`, the range is `[0.29, 1729/1800]` with `1729/1800 ≈ 0.9606`, and it
   contains every target `τ ∈ {0.30, 0.50, 0.70, 0.90}`.

**Formalization Note.** `≈ v` to three (four) decimals is `|value − v| < 0.0005` (`< 0.00005`).
`N ≥ 2` and `p_d ≠ 1` (resp. `p_d < 1`, which for a probability is the same) are the cases in
which the paper's quotients are defined. -/
theorem appendixC3_mixing :
    (∀ (N : ℕ) (pd τ x : ℝ), 2 ≤ N → pd ≠ 1 →
      (τ = expectedTruthRate N pd x ↔ x = mixingProb N pd τ)) ∧
    (∀ (N : ℕ) (pd τ : ℝ), 2 ≤ N → pd < 1 →
      ((0 ≤ mixingProb N pd τ ∧ mixingProb N pd τ ≤ 1) ↔
        (pd / N + ((N : ℝ) - 1) / N * pd ≤ τ ∧ τ ≤ pd / N + ((N : ℝ) - 1) / N * 1)) ∧
      pd / N + ((N : ℝ) - 1) / N * pd = pd ∧
      pd / N + ((N : ℝ) - 1) / N * 1 = 1 - (1 - pd) / N) ∧
    mixingProb 18 0.29 0.30 = 1189 / 1207 ∧ |mixingProb 18 0.29 0.30 - 0.985| < 0.0005 ∧
    mixingProb 18 0.29 0.50 = 829 / 1207 ∧ |mixingProb 18 0.29 0.50 - 0.687| < 0.0005 ∧
    mixingProb 18 0.29 0.70 = 469 / 1207 ∧ |mixingProb 18 0.29 0.70 - 0.389| < 0.0005 ∧
    mixingProb 18 0.29 0.90 = 109 / 1207 ∧ |mixingProb 18 0.29 0.90 - 0.090| < 0.0005 ∧
    (1 : ℝ) - (1 - 0.29) / 18 = 1729 / 1800 ∧ |(1729 / 1800 : ℝ) - 0.9606| < 0.00005 ∧
    ∀ τ ∈ ({0.30, 0.50, 0.70, 0.90} : Set ℝ), 0.29 ≤ τ ∧ τ ≤ 1 - (1 - 0.29) / 18 := by sorry

end ExpSchoolChoice
