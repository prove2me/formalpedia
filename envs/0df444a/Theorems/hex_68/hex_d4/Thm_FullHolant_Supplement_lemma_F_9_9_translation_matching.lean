-- Prove2me | Theorems.hex_68.hex_d4.Thm_FullHolant_Supplement_lemma_F_9_9_translation_matching
-- name    : FullHolant.Supplement.lemma_F_9_9_translation_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:13.366015+00:00
-- url     : https://prove2.me/theorems/68d4cda1-1920-52de-bdd8-3c30f6f0a42c
-- title:
--   (F.41) — $\{t, t+h\}$, $h = p+q$, is a perfect matching of $\mathbb F_2^3 \setminus \{p,q\}$, and each edge determines $h$
-- statement:
--   Work in $\mathbb F_2^3$.
--
--   1. **(F.41) is a perfect matching.** Let $p \neq q$ and $h = p + q$. For every $t \in \mathbb F_2^3 \setminus \{p, q\}$, the translate $t + h$ again lies in $\mathbb F_2^3 \setminus \{p,q\}$, differs from $t$, and satisfies $(t + h) + h = t$. So $t \mapsto t + h$ is a fixed-point-free involution of the six remaining points, and
--   $$P_{pq} = \{\{t, t+h\} : t \in \mathbb F_2^3 \setminus \{p,q\}\}$$
--   is a perfect matching of them.
--   2. **An edge determines its translation.** If the unordered pairs $\{t, t+h\}$ and $\{s, s+h'\}$ coincide, then $h' = h$.
--
--   By item 2, an edge of $P_{pq}$ remembers the sum $p + q$. So an edge can lie in both $P_A$ and $P_B$ only when the two deleted pairs have the same sum. Distinct pairs with the same sum in $\mathbb F_2^3$ are disjoint, so this happens only when $A \cap B = \emptyset$. This is why the overlap clause of Lemma F.9.7 does not apply to the Reed–Muller exception $R^{\mathrm{cen}}_8$.
--
--   **Formalization Note.** Points of $\mathbb F_2^3$ are functions `Fin 3 → ZMod 2`. Equality of unordered pairs is spelled out as the two possible matchings of endpoints.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.9.9, Eq. (F.41) ('for p ≠ q and h = p + q one has P_pq = {{t, t+h} : t ∈ F_2^3 \ {p,q}}') and the following discussion of R^cen_8 ('For deleted variables p, q, the surviving pairs are {t, t+p+q} ... A matching edge can therefore belong to both P_A and P_B, for distinct A, B, only when A ∩ B = ∅'), p.F-64 (PDF p.82).

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

namespace FullHolant.Supplement

theorem lemma_F_9_9_translation_matching :
    (∀ p q t : Fin 3 → ZMod 2, p ≠ q → t ≠ p → t ≠ q →
      t + (p + q) ≠ p ∧ t + (p + q) ≠ q ∧ t + (p + q) ≠ t ∧ t + (p + q) + (p + q) = t) ∧
    (∀ t s h h' : Fin 3 → ZMod 2,
      (s = t ∧ s + h' = t + h) ∨ (s = t + h ∧ s + h' = t) → h' = h) := by sorry

end FullHolant.Supplement
