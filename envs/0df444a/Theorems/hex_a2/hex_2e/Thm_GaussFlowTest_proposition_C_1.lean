-- Prove2me | Theorems.hex_a2.hex_2e.Thm_GaussFlowTest_proposition_C_1
-- name    : GaussFlowTest.proposition_C_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:30.183298+00:00
-- url     : https://prove2.me/theorems/a22ea182-9883-5b2c-be75-68930b866610
-- title:
--   Proposition C.1 — rejection gap $L$ ⇒ $q\lceil L^{-1}\log(1/\delta)\rceil$ copies; tolerant threshold rule with $q\lceil 8L(L-\mathcal U)^{-2}\log(2/\delta)\rceil$ copies
-- statement:
--   Let $M$ blocks reject independently, each with probability $r$ ($\bar Y$ the fraction of rejecting blocks, (C.5)).
--
--   1. Non-tolerant: for $0<L\le1$, $0<\delta<1$ and $M=\lceil L^{-1}\log(1/\delta)\rceil$, the rule "accept iff every block accepts" accepts a target ($r=0$) with probability $(1-0)^M=1$, and accepts an input with $L\le r\le1$ with probability $(1-r)^M\le\delta$ (C.6).
--   2. Tolerant: for $0\le\mathcal U<L\le1$, $0<\delta<1$ and $M=\lceil 8L(L-\mathcal U)^{-2}\log(2/\delta)\rceil$, the rule "accept iff $\bar Y<(L+\mathcal U)/2$" has $\Pr[\bar Y\ge(L+\mathcal U)/2]\le\delta/2$ when $0\le r\le\mathcal U$ and $\Pr[\bar Y<(L+\mathcal U)/2]\le\delta/2$ when $L\le r\le1$ (C.7).
--
--   The test uses $qM$ copies.
--
--   Differences from the source:
--   - encoding: independent Bernoulli block outcomes and the copy count $qM$ → binomial sums `thresholdAccept` and $(1-r)^M$ in the number $M$ of blocks; reason: the copy count is $q$ times the block count by construction
--   - encoding: non-tolerant case with far rejection at least $L>0$, and '$0<\delta<1$' printed after (C.7) → $0<L\le1$ and $0<\delta<1$ in the non-tolerant clause too; reason: a rejection probability is at most $1$, so for $L>1$ there is no far input and the clause is vacuous; for $\delta\ge1$ the error bound $\le\delta$ is trivial
-- source:
--   arXiv:2609.40270v1, Proposition C.1, p. 14

import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Proposition C.1** (from rejection gaps to testing guarantees), arXiv:2609.40270v1, p. 14.
Blocks reject independently with probability `r`. Non-tolerant case: with `M = ⌈L⁻¹ log(1/δ)⌉`
blocks, "accept iff every block accepts" accepts a target (`r = 0`) with probability `1` and a far
input (`r ≥ L`) with probability `(1 − r)^M ≤ δ`. Tolerant case: with
`M = ⌈8L/(L − 𝒰)² log(2/δ)⌉` blocks and threshold `(L + 𝒰)/2`, both errors are at most `δ/2`. The
number of copies is `qM`. -/
theorem proposition_C_1 :
    (∀ L δ : ℝ, 0 < L → L ≤ 1 → 0 < δ → δ < 1 →
      (1 - (0 : ℝ)) ^ ⌈L⁻¹ * Real.log (1 / δ)⌉₊ = 1 ∧
        ∀ r : ℝ, L ≤ r → r ≤ 1 → (1 - r) ^ ⌈L⁻¹ * Real.log (1 / δ)⌉₊ ≤ δ) ∧
    (∀ U L δ : ℝ, 0 ≤ U → U < L → L ≤ 1 → 0 < δ → δ < 1 →
      (∀ r : ℝ, 0 ≤ r → r ≤ U →
        1 - thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2) ∧
      (∀ r : ℝ, L ≤ r → r ≤ 1 →
        thresholdAccept ⌈8 * L / (L - U) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤ δ / 2)) := by sorry

end GaussFlowTest
