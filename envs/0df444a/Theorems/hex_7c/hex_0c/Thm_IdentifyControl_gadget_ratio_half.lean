-- Prove2me | Theorems.hex_7c.hex_0c.Thm_IdentifyControl_gadget_ratio_half
-- name    : IdentifyControl.gadget_ratio_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:42:51.60371+00:00
-- url     : https://prove2.me/theorems/7c0cfce0-c6f4-581d-a3e9-46201aead15f
-- title:
--   A $c\ln|X|$-approximate identifying set gives a $c(2+\delta)\ln|U|$-approximate set cover
-- statement:
--   Let $c > 0$ and $\delta > 0$. There is $N \in \mathbb N$ with the following property. Let $U = \{0, \dots, n-1\}$ with $n \ge N$, let $\mathcal S = \{T_0, \dots, T_{r-1}\}$ be a family of subsets of $U$ whose union is $U$, and let $X$ be the point set of the set-cover gadget in the proof of Theorem 6.2. If $S$ is an identifying set for $X$ that is a $c \ln|X|$-approximation, i.e.
--
--   $$
--   |S| \le c \ln|X| \cdot |S'| \quad\text{for every identifying set } S' \text{ for } X,
--   $$
--
--   then for every set cover $\mathcal C_0$ of $U$ there is a set cover $\mathcal C$ with
--
--   $$
--   |\mathcal C| \le c\,(2+\delta)\,\ln|U| \cdot |\mathcal C_0| .
--   $$
--
--   This strengthens the combinatorial core of Theorem 6.2. For any $c < \frac12$ one can choose $\delta$ with $c(2+\delta) < 1$, so a $c\ln|X|$-approximation for minimum identifying sets gives a better-than-$\ln|U|$ approximation for Set Cover on large instances, for every optimum $m^* \ge 1$. Combined with the Set Cover inapproximability of Dinur and Steurer, this suggests that Theorem 6.2 holds with any constant below $\frac12$ in place of $\frac14$.
--
--   **Formalization Note** $X$ is `Xsc fam` from the definition `IdentifyControl_SetCoverX`, and $|X|$ is `Set.ncard`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, pp. 18-19 (PDF 19-20) (strengthened: any constant c < 1/2 instead of 1/4, no restriction m* > 5)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem gadget_ratio_half (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (n r : ℕ) (fam : Fin r → Finset (Fin n)), (∀ u : Fin n, ∃ T, u ∈ fam T) → N ≤ n →
      ∀ S : Finset (Arc n r), IsIdentifying (Xsc fam) S →
      (∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' →
        (S.card : ℝ) ≤ c * Real.log (Xsc fam).ncard * S'.card) →
      ∀ C₀ : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) →
      ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
        (C.card : ℝ) ≤ c * (2 + δ) * Real.log n * C₀.card := by sorry

end IdentifyControl
