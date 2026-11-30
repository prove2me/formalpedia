-- Prove2me | Theorems.hex_5e.hex_55.Thm_CasiniHuerta_Entropy_interval_entropies_extensive
-- name    : CasiniHuerta.Entropy.interval_entropies_extensive
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:23.968086+00:00
-- url     : https://prove2.me/theorems/5e55d886-de8e-410f-acfe-3ce7166a0028
-- title:
--   Eqs. (2)–(4) — the Dirac and Hubeny–Rangamani multi-interval entropies give an extensive mutual information
-- statement:
--   Represent a finite union of open intervals $X = \bigcup_{i=1}^p(a_i,b_i)$ of the line by its endpoint pairs, and let $I(X,Y) = S(X)+S(Y)-S(X\cup Y)$. Let $A, B, C$ be three such unions whose intervals are pairwise disjoint (non-intersecting regions). Then the mutual information is **extensive**,
--   $$I(A, B\cup C) = I(A,B) + I(A,C), \qquad (3)$$
--   in both of the following cases:
--
--   1. $S$ is the Hubeny–Rangamani entropy (4), $S(X) = \sum_{i,j}S_1(|a_i-b_j|) - \sum_{i<j}S_1(|a_i-a_j|) - \sum_{i<j}S_1(|b_i-b_j|)$, for an arbitrary single-interval function $S_1$;
--   2. $S$ is the free massless Dirac entropy (2), $S(X) = \frac13\big(\sum_{i,j}\log|a_i-b_j| - \sum_{i<j}\log|a_i-a_j| - \sum_{i<j}\log|b_i-b_j| - p\log\epsilon\big)$, for every cutoff $\epsilon>0$.
--
--   The Dirac formula is the only exactly known multicomponent entropy in quantum field theory; its extensivity motivates the paper's study of extensive theories.
--
--   Differences from the source:
--   - encoding: regions X = X₁ ∪ … ∪ X_p, sums over i < j → finite sets of endpoint pairs (a_i, b_i); pairs i < j enumerated by increasing left endpoint; reason: the components of a disjoint union of open intervals are determined by the set, and every summand is symmetric in i, j, so the values agree
--   - encoding: log|a_i - b_j| for non-intersecting intervals (−∞ when two intervals touch) → Real.log with log 0 = 0 at touching intervals; reason: the identity holds termwise for any function in place of log, so touching configurations, where (2) is not finite, satisfy it with Lean's value; separated configurations are unchanged
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 1 (PDF 1), Eqs. (2)–(3); p. 2 (PDF 2), Eq. (4) and the sentence following it

import Mathlib
import Definitions.hex_ab.hex_42.Def_CasiniHuerta_Entropy_IntervalFamily

namespace CasiniHuerta.Entropy

/-- arXiv:0812.1773v2, Eqs. (2)–(4), pp. 1–2 (PDF 1–2). Both multi-interval entropy formulas give
an extensive mutual information (3), `I(A, B ∪ C) = I(A, B) + I(A, C)`, for every three finite
families `A, B, C` of open intervals whose intervals are pairwise disjoint:
1. the Hubeny–Rangamani formula (4), for every single-interval entropy function `S₁`;
2. the free massless Dirac formula (2), for every cutoff `ε > 0`. -/
theorem interval_entropies_extensive :
    (∀ (S₁ : ℝ → ℝ) (A B C : Finset (ℝ × ℝ)),
      IsIntervalFamily A → IsIntervalFamily B → IsIntervalFamily C →
      DisjointFamilies A B → DisjointFamilies A C → DisjointFamilies B C →
      familyMI (hrEntropy S₁) A (B ∪ C) =
        familyMI (hrEntropy S₁) A B + familyMI (hrEntropy S₁) A C) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (A B C : Finset (ℝ × ℝ)),
      IsIntervalFamily A → IsIntervalFamily B → IsIntervalFamily C →
      DisjointFamilies A B → DisjointFamilies A C → DisjointFamilies B C →
      familyMI (diracEntropy ε) A (B ∪ C) =
        familyMI (diracEntropy ε) A B + familyMI (diracEntropy ε) A C) := by sorry

end CasiniHuerta.Entropy
