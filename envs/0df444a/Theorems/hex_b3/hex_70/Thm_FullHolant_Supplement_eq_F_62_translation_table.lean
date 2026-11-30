-- Prove2me | Theorems.hex_b3.hex_70.Thm_FullHolant_Supplement_eq_F_62_translation_table
-- name    : FullHolant.Supplement.eq_F_62_translation_table
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:23:15.330123+00:00
-- url     : https://prove2.me/theorems/b370f815-cbdd-5b6b-b7a1-5580f87c8fbf
-- title:
--   Equation (F.62) — the seven translation matchings $\{\{t,t+h\}\}$ of $\mathbb F_2^3$ and their table
-- statement:
--   Identify the labels $0,\dots,7$ with vectors of $\mathbb F_2^3$ through their three-bit binary expansions, so that addition is bitwise xor $\oplus$.
--
--   1. **Each row is a perfect matching.** For every $h \neq 0$, the map $t \mapsto t \oplus h$ is a fixed-point-free involution of $\{0,\dots,7\}$. Hence $\{\{t, t\oplus h\} : t \in \mathbb F_2^3\}$ is a perfect matching of the eight labels.
--   2. **Every pair lies in exactly one row.** For distinct labels $a \neq b$, the unique $h \neq 0$ with $b = a \oplus h$ is $h = a \oplus b$.
--   3. **The table.** Each row of (F.62),
--
--   | $h$ | pairs |
--   |---|---|
--   | 001 | 01, 23, 45, 67 |
--   | 010 | 02, 13, 46, 57 |
--   | 011 | 03, 12, 47, 56 |
--   | 100 | 04, 15, 26, 37 |
--   | 101 | 05, 14, 27, 36 |
--   | 110 | 06, 17, 24, 35 |
--   | 111 | 07, 16, 25, 34 |
--
--   consists of four pairs $\{x,y\}$ with $x \oplus y = h$ that together cover the eight labels exactly once.
--   4. **Count.** The seven rows contain $7 \cdot 4 = \binom82 = 28$ pairs.
--
--   Items 1–4 show that (F.62) partitions all $28$ pairs of labels into seven perfect matchings indexed by the nonzero translations $h$. In particular, removing the edge $pq$ from row $h = p \oplus q$ leaves a perfect matching $P_{pq}$ of the six residual variables, which is the translation form of Theorem F.A.7.
--
--   **Formalization Note.** Labels are natural numbers below $8$ (or `Fin 8`), $\oplus$ is `^^^`, and the table is an explicit list of pairs.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Proposition F.A.6, Equation (F.62) ('With labels 0,...,7 interpreted as three-bit vectors, one remaining family is given by the matchings below ... h, {{t, t+h} : t ∈ F_2^3}: 001 01,23,45,67; 010 02,13,46,57; 011 03,12,47,56; 100 04,15,26,37; 101 05,14,27,36; 110 06,17,24,35; 111 07,16,25,34. For a deleted pair p,q, removing the edge pq from the row h = p+q gives P_pq'), p.F-77 (PDF p.95).

import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic

namespace FullHolant.Supplement

theorem eq_F_62_translation_table :
    (∀ h t : Fin 8, h.val ≠ 0 →
        t.val ^^^ h.val < 8 ∧ (t.val ^^^ h.val) ^^^ h.val = t.val ∧ t.val ^^^ h.val ≠ t.val) ∧
    (∀ a b : Fin 8, a ≠ b →
        a.val ^^^ b.val < 8 ∧ a.val ^^^ b.val ≠ 0 ∧ b.val = a.val ^^^ (a.val ^^^ b.val) ∧
        ∀ h : Fin 8, b.val = a.val ^^^ h.val → h.val = a.val ^^^ b.val) ∧
    (∀ row ∈ ([(1, [(0, 1), (2, 3), (4, 5), (6, 7)]), (2, [(0, 2), (1, 3), (4, 6), (5, 7)]),
              (3, [(0, 3), (1, 2), (4, 7), (5, 6)]), (4, [(0, 4), (1, 5), (2, 6), (3, 7)]),
              (5, [(0, 5), (1, 4), (2, 7), (3, 6)]), (6, [(0, 6), (1, 7), (2, 4), (3, 5)]),
              (7, [(0, 7), (1, 6), (2, 5), (3, 4)])] : List (ℕ × List (ℕ × ℕ))),
        (∀ e ∈ row.2, e.1 ^^^ e.2 = row.1) ∧
        (row.2.flatMap (fun e => [e.1, e.2])).Nodup ∧
        (row.2.flatMap (fun e => [e.1, e.2])).length = 8 ∧
        ∀ x ∈ row.2.flatMap (fun e => [e.1, e.2]), x < 8) ∧
    7 * 4 = Nat.choose 8 2 := by sorry

end FullHolant.Supplement
