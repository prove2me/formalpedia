-- Prove2me | Theorems.hex_79.hex_ba.Thm_ContractMechDesigner_theorem_4_3
-- name    : ContractMechDesigner.theorem_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:51.362607+00:00
-- url     : https://prove2.me/theorems/79ba9266-84c9-57b1-bed3-c93dae3a0b36
-- title:
--   Theorem 4.3 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$) — PoDM and PoA tend to 1, with an explicit harmonic-number bound (MHR)
-- statement:
--   Fix $r$ and an MHR contribution law $F$ (Assumption 2.3); $U^*=U^*(n)$ is the optimal payoff of an instance with $n$ agents sharing $r$ and $F$, and $H_n=1+\frac12+\dots+\frac1n$.
--   (b) For every $n\ge1$: $U^*\le U_{\mathrm{sb}}\le U_{\mathrm{fb}}$ and
--   $$U_{\mathrm{fb}}\le\Big(1-\frac{\ln H_n}{H_n}\Big)^{-1}\Big(1-\Big(1-\frac{1-F(0)}{e^{H_n-\ln H_n+1}}\Big)^n\Big)^{-1}U^*.$$
--   (a) For every $\varepsilon>0$ there is $N$ with $U_{\mathrm{fb}}\le(1+\varepsilon)U^*$ for all $n\ge N$, so PoDM and PoA tend to $1$.
--   (c) There are $C$ and $N\ge3$ with the displayed factor at most $1+C\log\log n/\log n$ for $n\ge N$.
--
--   Differences from the source:
--   - encoding: ratio bound PoDM $\le$ PoA $\le B_n$ → multiplicative inequality between the benchmark and the payoff; reason: $x/0=0$ in Lean; the multiplicative form is the ratio bound whenever the payoff is positive, which it is under Assumption 2.3
--   - reading: 'PoDM and PoA asymptotically approach 1' → $U^*\le U_{\mathrm{sb}}\le U_{\mathrm{fb}}$ for every $n$ and $U_{\mathrm{fb}}\le(1+\varepsilon)U^*$ for $n\ge N(\varepsilon)$; reason: both ratios are at least 1 (p. 18), so this is convergence to 1
--   - reading: $=1+O_n(\log\log n/\log n)$ → $\exists C,N$: factor $\le1+C\log\log n/\log n$ for $n\ge N$; $C,N$ may depend on $F(0)$; reason: the factor depends on $F$ only through $F(0)$; $N\ge3$ keeps $\log\log n>0$
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
--   - encoding: $U^*=\max_t U(t)$ → `optimalPayoff` = supremum of $U(t)$ over $t\in\mathbb R^m_+$; reason: the supremum is the maximum when attained (Theorem 3.1); no instance changes
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 4.3, p. 19 (PDF 20); proof §C.5, pp. 46–48 (PDF 47–49)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 4.3, p. 19 (PDF 20); proof in §C.5, pp. 46–48 (PDF 47–49): for agents with
identical expected rewards `r` and MHR contribution law `F`, PoDM and PoA tend to `1` as
`n → ∞`; with `H_n = 1 + 1/2 + ⋯ + 1/n`,
`PoDM ≤ PoA ≤ (1 − ln H_n/H_n)^{-1} (1 − (1 − (1 − F(0))/e^{H_n − ln H_n + 1})^n)^{-1}
= 1 + O_n(log log n/log n)`.

**Formalization Note.** Fixed `r` and `F`; `U* = U*(n)` is the optimal payoff of an instance with
`n` agents sharing `r` and `F`. Three clauses: (b) for every `n ≥ 1`, `U* ≤ U_sb ≤ U_fb` (so
`1 ≤ PoDM ≤ PoA`, p. 18) and `U_fb ≤ B_n U*` with the displayed `B_n`; (a) for every `ε > 0` there is
`N` with `U_fb ≤ (1 + ε) U*` for all `n ≥ N` (with (b), both ratios tend to `1`); (c) there are `C`
and `N` (depending on `F(0)`) with `B_n ≤ 1 + C log log n/log n` for `n ≥ N`. The page's proof
applies Lemma C.15 (stated for continuous positive MHR laws) to `F` conditioned on `w ≥ 0`, which
may have an atom at `r`; no continuity premise is added (see `MODERATION_NOTES.md`). -/
theorem theorem_4_3 (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    (hmhr : IsMHR μ) :
    (∀ {n m : ℕ} (I : Instance n m), 0 < n → (∀ i, reward I i = r) →
      (∀ i, contribLaw I i = μ) →
      optimalPayoff I ≤ secondBest μ n ∧ secondBest μ n ≤ firstBest μ n ∧
        firstBest μ n ≤
          (1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))⁻¹ *
            (1 - (1 - (1 - cdf μ 0) /
              Real.exp ((harmonic n : ℝ) - Real.log (harmonic n : ℝ) + 1)) ^ n)⁻¹ *
            optimalPayoff I) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {n m : ℕ} (I : Instance n m), N ≤ n → 0 < n →
      (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      firstBest μ n ≤ (1 + ε) * optimalPayoff I) ∧
    (∃ C : ℝ, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 - Real.log (harmonic n : ℝ) / (harmonic n : ℝ))⁻¹ *
          (1 - (1 - (1 - cdf μ 0) /
            Real.exp ((harmonic n : ℝ) - Real.log (harmonic n : ℝ) + 1)) ^ n)⁻¹ ≤
        1 + C * (Real.log (Real.log n) / Real.log n)) := by sorry

end ContractMechDesigner
