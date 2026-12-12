-- Prove2me | Theorems.hex_77.hex_89.Thm_ExPostPrivacy_compProd_renyi
-- name    : ExPostPrivacy.compProd_renyi
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:34:19.242574+00:00
-- url     : https://prove2.me/theorems/7789bb8b-f3ca-5cc6-aaeb-69991ea87283
-- title:
--   One-sided Rényi composition for joint kernel laws
-- statement:
--   Fix an order $a>1$ on standard Borel spaces. Assume that the Rényi divergence from a first law $P$ to $Q$ is at most $u$ and that, for every first outcome $y$, the conditional divergence from $K(y)$ to $L(y)$ is at most $v$. The divergence from the joint law of $P,K$ to that of $Q,L$ is at most $u+v$.
-- source:
--   Supporting result for Rogers et al. https://arxiv.org/pdf/2306.13824 Lemma 2.4. This is an auxiliary statement in the textbook formalization.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory ZCDPtoGDP.Sharp
open scoped ProbabilityTheory ENNReal NNReal

namespace ExPostPrivacy

theorem compProd_renyi {Y Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] (P Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (K L : Kernel Y Z)
    [IsMarkovKernel K] [IsMarkovKernel L] (a u v : ℝ) (ha : 1 < a)
    (h : renyiDiv a P Q ≤ (u : EReal)) (hk : ∀ y, renyiDiv a (K y) (L y) ≤ (v : EReal)) :
    renyiDiv a (P ⊗ₘ K) (Q ⊗ₘ L) ≤ ((u+v : ℝ) : EReal) := by sorry

end ExPostPrivacy
