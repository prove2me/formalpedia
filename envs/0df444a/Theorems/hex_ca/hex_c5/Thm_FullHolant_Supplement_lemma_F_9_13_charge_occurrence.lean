-- Prove2me | Theorems.hex_ca.hex_c5.Thm_FullHolant_Supplement_lemma_F_9_13_charge_occurrence
-- name    : FullHolant.Supplement.lemma_F_9_13_charge_occurrence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:21.077507+00:00
-- url     : https://prove2.me/theorems/cac59478-7c8a-5e4f-be7d-c3bd7407fdad
-- title:
--   Lemma F.9.13 — half-charges in $4\mathbb Z$ force anti-diagonal binary and EO quaternary boundaries; occurrence reduction leaves at most two vertices
-- statement:
--   For a string $x \in \{0,1\}^r$ the half-charge is $\chi_r(x) = \mathrm{wt}(x) - r/2$.
--
--   1. **Charge conservation.** If every vertex half-charge $\chi_i$ lies in $4\mathbb Z$, so does any finite sum $\sum_i \chi_i$. Since each internal $X$-edge contributes half-charge zero, this makes every supported boundary half-charge of a gadget lie in $4\mathbb Z$.
--   2. **Binary boundaries are anti-diagonal.** If $0 \le w \le 2$ and $w - 1 \in 4\mathbb Z$, then $w = 1$. Thus a binary boundary tensor is supported on weight one, i.e. it is anti-diagonal.
--   3. **Quaternary boundaries are EO.** If $0 \le w \le 4$ and $w - 2 \in 4\mathbb Z$, then $w = 2$. Thus a quaternary boundary tensor is supported on the half-weight layer, i.e. it is EO.
--   4. **Occurrence reduction.** Every $k \ge 0$ can be written as
--   $$k = j + 2m, \qquad j \le 2,\quad 2m \le k .$$
--   Each replacement of three $b$-vertices by one $b$-vertex and one $c\,RM_8$-vertex lowers the number of $b$-vertices by two. So $m$ replacements leave $j \le 2$ occurrences, and the instance grows only linearly.
--
--   These facts make the Bell-signature reduction of Lemma F.9.13 work. At most two occurrences of $I$ or $Y$ remain. The residual boundary tensors are anti-diagonal (binary) or EO (quaternary), where identities (F.50) and (F.52) evaluate the occurrences by $X$-closures.
--
--   **Formalization Note.** Half-charges are integers, and weights are natural numbers cast to $\mathbb Z$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.9.13 ('Thus any three b-vertices can be replaced by one b-vertex and one cRM_8-vertex, reducing their number by two. Repeating this operation leaves at most two occurrences, with linear growth in the instance size ... All supported half-charges in F lie in 4Z. Charge conservation across edges therefore makes every binary boundary tensor over F anti-diagonal and every quaternary boundary tensor EO'), p.F-67 (PDF p.85).

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FullHolant.Supplement

theorem lemma_F_9_13_charge_occurrence :
    (∀ {ι : Type} (s : Finset ι) (χ : ι → ℤ), (∀ i ∈ s, (4 : ℤ) ∣ χ i) → (4 : ℤ) ∣ ∑ i ∈ s, χ i) ∧
    (∀ w : ℕ, w ≤ 2 → (4 : ℤ) ∣ (w : ℤ) - 1 → w = 1) ∧
    (∀ w : ℕ, w ≤ 4 → (4 : ℤ) ∣ (w : ℤ) - 2 → w = 2) ∧
    (∀ k : ℕ, ∃ m j : ℕ, j ≤ 2 ∧ k = j + 2 * m ∧ 2 * m ≤ k) := by sorry

end FullHolant.Supplement
