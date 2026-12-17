-- Prove2me | Theorems.hex_50.hex_6d.Thm_ContractMechDesigner_lemma_C_12
-- name    : ContractMechDesigner.lemma_C_12
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:42.144561+00:00
-- url     : https://prove2.me/theorems/506d082b-7127-5c16-b459-ba58559bd50c
-- title:
--   Lemma C.12 — lower bound on $U(\alpha)$ for MHR contributions
-- statement:
--   For $n$ agents with identical reward $r$ and MHR contribution law $F$ (Assumption 2.3) and a linear contract $\alpha\in[0,1]$,
--   $$U(\alpha)\ge\max_{k\in[n]}r(1-\alpha)\Big(1-\big(1-\tfrac1e(1-F^k(r(1-\alpha)))\big)^{n/k}\Big).$$
--
--   Differences from the source:
--   - encoding: $\max_{k\in[n]}$ → the bound for every $k\in[1,n]$; reason: a maximum is bounded iff every term is
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Lemma C.12, p. 42 (PDF 43)

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

/-- Bai, Feng, Liu, Ma and Xiao, *Contracting with a Mechanism Designer*, arXiv:2507.12054v2,
Lemma C.12, p. 42 (PDF 43): for agents with identical reward `r` and MHR contribution law
`F`, and a linear contract `α ∈ [0, 1]`, the principal's utility satisfies
`U(α) ≥ max_{k ∈ [n]} r(1 − α)(1 − (1 − (1 − F^k(r(1 − α)))/e)^{n/k})`.

**Formalization Note.** The maximum over `k` is stated as the bound for every `k ∈ [1, n]`;
`n/k` is a real exponent. Agents are only required to share `r` and `F` (as on the page); the
instance is otherwise arbitrary. -/
theorem lemma_C_12 {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    r * (1 - α) *
        (1 - (1 - (1 - cdf μ (r * (1 - α)) ^ k) / Real.exp 1) ^ ((n : ℝ) / k)) ≤
      principalUtility I (linearContract m α) := by sorry

end ContractMechDesigner
