-- Prove2me | Theorems.hex_d7.hex_b0.Thm_RecoveryStorage3SUM_Tradeoff_answer_rule
-- name    : RecoveryStorage3SUM.Tradeoff.answer_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:48:29.724134+00:00
-- url     : https://prove2.me/theorems/d7b062a1-c3c0-58a4-841a-2b279af8ac0d
-- title:
--   After Claim 4.9: $\min_j z_j(c)>0$ iff $\mathrm{count}(c)>0$
-- statement:
--   Correctness of the answer rule, paragraph after Claim 4.9, p.13.
--
--   The query procedure answers *yes* for a target $c$ iff $\min_j z_j(c)>0$, i.e. iff $z_j(c)>0$ for every run $j\in[J]$. Let $\mathrm{count}=\mathrm{count}_{A'\times B'}(c)\ge0$. Suppose that
--
--   1. $z_j(c)\ge\mathrm{count}$ for every run $j$ (Claim 4.9, first part);
--   2. some run $j_0$ satisfies $z_{j_0}(c)=\mathrm{count}$, for instance a run that is clean for $c$ and whose $\mathrm{Recover}(r)$ outputs all of $M_r$ (Claim 4.9, second part, and Corollary 4.11).
--
--   Then
--
--   $$\bigl(\forall j\in[J]:\ z_j(c)>0\bigr)\iff\mathrm{count}_{A'\times B'}(c)>0.$$
--
--   So the answer is correct whenever such a run exists, and a target with $\mathrm{count}>0$ is always answered *yes*.
--
--   **Formalization Note** The values $z_j(c)$ form a function $\mathrm{Fin}\,J\to\mathbb Z$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.3, paragraph after Claim 4.9 (answer is yes iff min_j z_j(c) > 0), p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- After Claim 4.9, p.13: the answer for a target `c` is *yes* iff `min_j z_j(c) > 0`. If every
run satisfies `z_j(c) ≥ count(c)` and some run (clean, recovering all of `M_r`) has
`z_j(c) = count(c)`, then the answer is *yes* exactly when `count(c) > 0`. -/
theorem answer_rule (J : ℕ) (z : Fin J → ℤ) (count : ℤ) (hcount : 0 ≤ count)
    (hz : ∀ j, count ≤ z j) (hex : ∃ j, z j = count) :
    (∀ j, 0 < z j) ↔ 0 < count := by sorry

end RecoveryStorage3SUM.Tradeoff
