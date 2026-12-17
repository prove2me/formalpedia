-- Prove2me | Theorems.hex_97.hex_69.Thm_ContractMechDesigner_theorem_6_3
-- name    : ContractMechDesigner.theorem_6_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:22:31.578925+00:00
-- url     : https://prove2.me/theorems/9769b789-9219-5cb4-b753-6901b279a6e0
-- title:
--   Theorem 6.3 (corrected: $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$) — unknown $n\in[1:\infty]$: no linear contract bounds PoA$(1,\infty)$ and PoDM$(1,\infty)$
-- statement:
--   For every bound $M>0$ there are a reward $r>0$ and an MHR contribution law $F$ satisfying Assumption 2.3 such that for every linear contract $\alpha\in[0,1]$ some $n\ge1$ and some instance with $n$ agents sharing $r$ and $F$ have $U_{\mathrm{sb}}(n)>0$, $U_{\mathrm{sb}}(n)\ge M\,U(\alpha,n)$ and $U_{\mathrm{fb}}(n)\ge M\,U(\alpha,n)$.
--
--   Differences from the source:
--   - reading: 'for any small constant $\varepsilon>0$ and agents with ... MHR $F$, no linear contract $\alpha$ satisfies that both PoA$(1,\infty)$ and PoDM$(1,\infty)$ have upper bounds' → for every $M>0$ there are $r$ and $F$ such that for every $\alpha$ some $n\ge1$ has $U_{\mathrm{sb}}(n)\ge M\,U(\alpha,n)$, $U_{\mathrm{fb}}(n)\ge M\,U(\alpha,n)$, $U_{\mathrm{sb}}(n)>0$; reason: the proof's 'stronger statement' (p. 59) with $\varepsilon=1/M$; for one fixed $F$ the literal claim is false ($U(\alpha,n)$ is non-decreasing in $n$ and $U_{\mathrm{sb}}\le r$); a zero utility counts as an infinite ratio
--   - correction: Definition 4.2: $U_{\mathrm{fb}}=\mathbb E[\max_i w_i]$ → $U_{\mathrm{fb}}=\mathbb E[(w_{\max})^+]$ (`firstBest`); reason: the sentence after Definition 4.2 (p. 18) and every proof (pp. 38, 40, 44, 47) use $\mathbb E[(w_{\max})^+]$; the two differ when contributions can be negative
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 6.3, p. 23 (PDF 24); proof §C.11, pp. 59–61 (PDF 60–62)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Theorem 6.3, p. 23 (PDF 24); proof in §C.11, pp. 59–61 (PDF 60–62): if the principal
only knows `n ∈ [1 : ∞]`, no linear contract keeps both `PoA(1, ∞)` and `PoDM(1, ∞)` bounded over
agents with identical expected rewards `r` and MHR contribution laws.

**Formalization Note.** Read as the proof's "stronger statement" (p. 59): for every bound `M > 0`
there are a reward `r > 0` and an admissible MHR law `F` such that for every linear contract
`α ∈ [0, 1]` some number of agents `n ≥ 1` (and an instance with `n` agents sharing `r` and `F`)
has `U_sb(n) > 0`, `U_sb(n) ≥ M U(α, n)` and `U_fb(n) ≥ M U(α, n)` (a zero utility counts as an
infinite ratio). Read literally for one fixed `F` the claim is false: `U(α, n)` is non-decreasing in
`n` and `U_sb(n) ≤ r`. The page's "for any small constant ε > 0" is the proof's `ε = 1/M`. -/
theorem theorem_6_3 :
    ∀ M : ℝ, 0 < M →
      ∃ (r : ℝ) (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), 0 < r ∧ Assumption23 μ ∧ IsMHR μ ∧
        ∀ α ∈ Icc (0 : ℝ) 1, ∃ (n m : ℕ) (I : Instance n m), 1 ≤ n ∧
          (∀ i, reward I i = r) ∧ (∀ i, contribLaw I i = μ) ∧ 0 < secondBest μ n ∧
          M * principalUtility I (linearContract m α) ≤ secondBest μ n ∧
          M * principalUtility I (linearContract m α) ≤ firstBest μ n := by sorry

end ContractMechDesigner
