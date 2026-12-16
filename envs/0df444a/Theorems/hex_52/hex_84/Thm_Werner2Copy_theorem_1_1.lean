-- Prove2me | Theorems.hex_52.hex_84.Thm_Werner2Copy_theorem_1_1
-- name    : Werner2Copy.theorem_1_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:04.423533+00:00
-- url     : https://prove2.me/theorems/52846bea-0790-5cd4-857b-052a2ea022c6
-- title:
--   Theorem 1.1 — the Werner state $\rho_\alpha$ is 2-copy undistillable iff $-\tfrac12\le\alpha\le1$; NPT and 2-copy undistillable on $[-\tfrac12,-\tfrac1d)$
-- statement:
--   For every $d\ge2$ and every $\alpha\in[-1,1]$, the Werner state $\rho_\alpha=(I_{d^2}+\alpha F_d)/(d^2+\alpha d)$ is 2-copy undistillable — no vector $\psi\in(\mathbb C^d)^{\otimes2}_{A_1A_2}\otimes(\mathbb C^d)^{\otimes2}_{B_1B_2}$ of Schmidt rank at most two has $\langle\psi|(\rho_\alpha^\Gamma)^{\otimes2}|\psi\rangle<0$ — if and only if $-\tfrac12\le\alpha\le1$. In particular, whenever $-\tfrac12\le\alpha<-\tfrac1d$, $\rho_\alpha$ is NPT (its partial transpose is not positive semidefinite) and 2-copy undistillable.
--
--   The first conjunct of the Lean statement is literally the statement of the open platform goal `WernerTwoCopy.corollary_C` (Fraser, Huber, Pozsgay, Vona, Corollary C).
--
--   Differences from the source:
--   - encoding: "2-copy undistillable" (operational notion) → `¬ WernerTwoCopy.TwoCopyDistillable (werner d α)`, the Schmidt-rank-two criterion; reason: the paper takes the criterion of p. 1 as the definition; the published definition states it
--   - encoding: "iff $-\tfrac12\le\alpha\le1$" for $\alpha\in[-1,1]$ → binders $-1\le\alpha$, $\alpha\le1$ and the iff with $-1/2\le\alpha$; reason: $\alpha\le1$ is the standing range of the Werner family (p. 1)
--   - encoding: NPT → `¬ (partialTransposeB (werner d α)).PosSemidef`; reason: definition of NPT (p. 1)
-- source:
--   Fu, Gao, Park, A solution to 2-copy distillability of Werner states, arXiv:2607.21367v3, Theorem 1.1, p. 2

import Mathlib
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix
open scoped ComplexOrder
open WernerTwoCopy

namespace Werner2Copy

/-- **Theorem 1.1**, arXiv:2607.21367v3, p. 2. For every `d ≥ 2` and `α ∈ [−1, 1]`, the Werner state
`ρ_α = (I + αF_d)/(d² + αd)` is 2-copy undistillable if and only if `−1/2 ≤ α` (≤ 1). In particular,
whenever `−1/2 ≤ α < −1/d`, it is NPT (its partial transpose is not positive semidefinite) and
2-copy undistillable. The first conjunct is literally the statement of `WernerTwoCopy.corollary_C`. -/
theorem theorem_1_1 (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1) :
    (¬ TwoCopyDistillable (werner d α) ↔ -1 / 2 ≤ α) ∧
      (-1 / 2 ≤ α → α < -1 / (d : ℝ) →
        ¬ (partialTransposeB (werner d α)).PosSemidef ∧ ¬ TwoCopyDistillable (werner d α)) := by sorry

end Werner2Copy
