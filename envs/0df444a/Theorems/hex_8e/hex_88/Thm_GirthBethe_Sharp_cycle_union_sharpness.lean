-- Prove2me | Theorems.hex_8e.hex_88.Thm_GirthBethe_Sharp_cycle_union_sharpness
-- name    : GirthBethe.Sharp.cycle_union_sharpness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:45.164008+00:00
-- url     : https://prove2.me/theorems/8e88fbef-a960-5ae2-994d-69150fd578d6
-- title:
--   Sharpness in Theorem 1.3: disjoint unions of $g$-cycles attain $2^{2n/g}$
-- statement:
--   Let $n\ge1$, let $g\ge4$ be even, and suppose $g\mid 2n$. Then:
--
--   1. there is a $0$–$1$ matrix $A\in\{0,1\}^{n\times n}$ whose support graph $G_A$ is a disjoint union of cycles of length $g$ (every vertex has exactly two neighbours and every connected component has exactly $g$ vertices);
--   2. every such $0$–$1$ matrix satisfies $$\mathrm{per}(A)=2^{2n/g}\,\mathrm{Bethe}(A).$$
--
--   Indeed each $g$-cycle has exactly two perfect matchings, so $\mathrm{per}(A)=2^{2n/g}$, while every fractional perfect matching alternates $x,1-x$ around each cycle and the Bethe objective equals $1$ identically, so $\mathrm{Bethe}(A)=1$. This shows that the factor $2^{2n/g}$ in Theorem 1.3 cannot be improved.
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 3, Example 1.2 and the sharpness clause of Theorem 1.3

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent

open Finset
namespace GirthBethe.Sharp

/-- Sharpness clause of Theorem 1.3 (Example 1.2): when `g ∣ 2n`, 0–1 matrices whose support graph is a disjoint union of `g`-cycles exist, and each of them satisfies `per(A) = 2^{2n/g} Bethe(A)`. -/
theorem cycle_union_sharpness (n : ℕ) (hn : 0 < n) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g)
    (hdvd : g ∣ 2 * n) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A ∧ IsDisjointUnionOfCycles (supportGraph A) g) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A →
        IsDisjointUnionOfCycles (supportGraph A) g →
        A.permanent = (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A := by sorry

end GirthBethe.Sharp
