-- Prove2me | Theorems.hex_4c.hex_5c.Thm_ChoresWMMS_theorem_1
-- name    : ChoresWMMS.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:33.365623+00:00
-- url     : https://prove2.me/theorems/4c5c0b40-212f-5629-8753-393dec5b4762
-- title:
--   Theorem 1 — α-WMMS for canonical instances gives 4α-WMMS for all instances
-- statement:
--   For every $\alpha\ge1$: if every canonical instance (Definition 2, as printed, on agents $\mathrm{Fin}\,n$, $n\ge1$, and items $\mathrm{Fin}\,m$ in IDO order) has an $\alpha$-WMMS allocation, then every valid instance has a $4\alpha$-WMMS allocation. (As printed, a canonical instance has no zero-cost item, while the paper's reduction creates zero costs; the statement keeps Definition 2 as printed.)
--
--   Differences from the source:
--   - generalization: weights normalized (∑ w_i = 1, 0 < w_i < 1) and sorted w_1 ≥ ⋯ ≥ w_n → any positive weights in any order (Instance.Valid); reason: WMMS is invariant under scaling all weights (p. 5) and every notion is invariant under relabelling agents; the paper's instances are the special case
--   - encoding: agents a_1..a_n and items e_1..e_m; an allocation is an n-partition of M → a nonempty finite agent type N and a finite item type M; an allocation is a map A : M → N with bundles A_j = A⁻¹(j); reason: the same complete partitions with empty bundles allowed; the paper's N is nonempty
-- source:
--   arXiv:2510.06581v2, Theorem 1, p. 8 (proof in Appendix A.1, pp. 26-28)

import Definitions.hex_e1.hex_81.Def_ChoresWMMS_Canonical

namespace ChoresWMMS

/-- Theorem 1 (arXiv:2510.06581v2, p. 8): for `α ≥ 1`, if every canonical instance (Definition 2,
as printed) has an `α`-WMMS allocation, then every instance has a `4α`-WMMS allocation. -/
theorem theorem_1 (α : ℝ) (hα : 1 ≤ α)
    (hcan : ∀ (n m : ℕ) [NeZero n] (J : Instance (Fin n) (Fin m)),
      IsCanonical J → ∃ A : Fin m → Fin n, IsApproxWMMS J α A) :
    ∀ (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
      (I : Instance N M), I.Valid → ∃ A : M → N, IsApproxWMMS I (4 * α) A := by sorry

end ChoresWMMS
