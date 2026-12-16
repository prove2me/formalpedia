-- Prove2me | Theorems.hex_76.hex_54.Thm_Vosper_vosper
-- name    : Vosper.vosper
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:11:39.263959+00:00
-- url     : https://prove2.me/theorems/7654af3e-a555-5e11-8cc2-227f9dd33924
-- title:
--   Vosper's theorem
-- statement:
--   Let $p$ be prime and $A, B \subseteq \mathbb{Z}/p\mathbb{Z}$ with $|A|, |B| \ge 2$ and $|A + B| = |A| + |B| - 1 \le p - 2$. Then there are $d \ne 0$ and $a, b$ such that $A = \{a + id : 0 \le i < |A|\}$ and $B = \{b + jd : 0 \le j < |B|\}$: both sets are arithmetic progressions with the same common difference.
--
--   _Role:_ Vosper's inverse theorem for the equality case of the Cauchy–Davenport inequality.
--
--   Source: A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc. 31 (1956). An independent, machine-verified proof by Rasmus Østergaard, with assistance from ChatGPT, written by minimal fragments (Hamidoune's method) directly on Mathlib's Cauchy–Davenport. Another proof of the same theorem is on Prove2Me as `AbelianPromises.Dichotomy.vosper`.
-- source:
--   A. G. Vosper, The critical pairs of subsets of a group of prime order, J. London Math. Soc. 31 (1956), 200-205

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Definitions.hex_12.hex_18.Def_Vosper

open Finset Pointwise

theorem Vosper.vosper {p : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)} (ha : 2 ≤ #A) (hb : 2 ≤ #B)
    (he : #(A + B) = #A + #B - 1) (ht : #(A + B) + 2 ≤ p) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∃ a b, A = Vosper.progression a d #A ∧ B = Vosper.progression b d #B := by sorry
