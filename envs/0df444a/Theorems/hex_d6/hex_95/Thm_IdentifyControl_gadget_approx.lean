-- Prove2me | Theorems.hex_d6.hex_95.Thm_IdentifyControl_gadget_approx
-- name    : IdentifyControl.gadget_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:03.469816+00:00
-- url     : https://prove2.me/theorems/d695f0d9-b985-559d-9917-be93fb87db71
-- title:
--   Approximate identifying sets give covers of size $\le \alpha(k/\ell + m^*)$ (proof of Theorem 6.2)
-- statement:
--   Let $U = \{0, \dots, n-1\}$ and let $\mathcal S = \{T_0, \dots, T_{r-1}\}$ be a family of subsets of $U$ whose union is $U$. Put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$, and let $X$ be the point set of the set-cover gadget in the proof of Theorem 6.2, with coordinates $E = \{e_{T,i}\} \cup \{e'_j\}$.
--
--   Let $\alpha \in \mathbb R$, and let $S \subseteq E$ be an identifying set for $X$ that is an $\alpha$-approximation, i.e. $|S| \le \alpha\,|S'|$ for every identifying set $S'$ for $X$. Then for every set cover $\mathcal C_0 \subseteq \mathcal S$ of $U$ there is a set cover $\mathcal C$ of $U$ with
--
--   $$
--   |\mathcal C| \le \alpha \left( \frac{k}{\ell} + |\mathcal C_0| \right).
--   $$
--
--   Taking $\mathcal C_0$ to be a minimum set cover, with $|\mathcal C_0| = m^*$, gives the inequality $|\mathcal S'_i| \le \alpha (k/\ell + m^*)$ from the proof of Theorem 6.2. It transfers an approximation algorithm for minimum identifying sets into one for Set Cover, which is the reduction behind the $\frac14 \ln |X|$ inapproximability bound.
--
--   **Formalization Note** $X$ is `Xsc fam` from the definition `IdentifyControl_SetCoverX`. The approximation ratio is a real number $\alpha$; the source takes $\alpha = \frac14 \ln|X|$.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, pp. 18-19 (PDF 19-20): the pigeonhole bound |S'_i| <= (1/4) ln|X| (k/l + m*)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem gadget_approx {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (α : ℝ) (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S)
    (happrox : ∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' → (S.card : ℝ) ≤ α * S'.card)
    (C₀ : Finset (Fin r)) (hC₀ : ∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
      (C.card : ℝ) ≤ α * ((kk n : ℝ) / ll n + C₀.card) := by sorry

end IdentifyControl
