-- Prove2me | Theorems.hex_a3.hex_d6.Thm_StableFairRandom_theorem_3_9
-- name    : StableFairRandom.theorem_3_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:25.304105+00:00
-- url     : https://prove2.me/theorems/a3d6b316-7a8a-5b9a-b49e-fb7ad3813acd
-- title:
--   Theorem 3.9 — doubly-strong ex ante stable allocations exist and form a distributive lattice
-- statement:
--   Let $(I,J,(v_k)_{k\in I\cup J})$ be a finite market with $q\in\mathbb Z_{++}$, $\mathrm{dom}(v_k)\subseteq\{0,\dots,q\}^{A_k}$ and $v_k(0)=0$ for every agent, and suppose that every agent's valuation is M♮-concave. Then the set $S$ of doubly-strong ex ante stable allocations is nonempty and forms a distributive lattice under the induced AG-preference orders on the two sides: under the workers' order ($\pi\le_I\pi'$ iff $\widetilde C_i(\pi_i\vee\pi'_i)=\pi'_i$ for every $i\in I$) and under the firms' order ($\pi\le_J\pi'$ iff $\widetilde C_j(\pi_j\vee\pi'_j)=\pi'_j$ for every $j\in J$), where $\widetilde C_k$ is the Lorenz tie-breaking choice function induced by $v_k$.
--
--   Differences from the source:
--   - reading: The set of doubly-strong ex ante stable allocations forms a distributive lattice under the AG-preference orders of the two sides → `FormsDistribLattice` for the workers' unanimity order $\pi\le_I\pi' \iff \forall i,\ C_i(\pi_i\vee\pi'_i)=\pi'_i$, and separately for the firms' order $\le_J$: a `DistribLattice` structure on the set whose order is exactly that relation; reason: the paper's ordering by $(\succeq^{AG}_i)_{i\in I}$ is the unanimity order on the set (Alkan–Gale); a lattice is determined by its order. The fact that $\le_J$ is dual to $\le_I$ is not asserted, as the paper does not state it
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Theorem 3.9, p. 13

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak

namespace StableFairRandom

/-- **Theorem 3.9** (Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided
Discrete-Concave Market, arXiv:2606.18574v2, Theorem 3.9, p. 13). Suppose every agent's
valuation is M♮-concave. Then the set of doubly-strong ex ante stable allocations is nonempty
and forms a distributive lattice under the induced AG-preference orders on the two sides.

**Formalization Note.** Every finite market (either side may be empty) with the standing
assumptions of Section 2.1 (`q ≥ 1`, `dom(v_k) ⊆ {0,…,q}^{A_k}`, `v_k(0) = 0`) and M♮-concave
valuations. The induced AG-preference of agent `k` is Definition 3.1 for `C̃_k`
(`M.agMarket`). "Forms a distributive lattice under the induced AG-preference orders on the
two sides" is: the workers' unanimity order `π ≤_I π′ ⟺ ∀ i, C̃_i(π_i ∨ π′_i) = π′_i` is the
order of a distributive lattice structure on the set `S` of doubly-strong ex ante stable
allocations, and so is the firms' unanimity order `π ≤_J π′ ⟺ ∀ j, C̃_j(π_j ∨ π′_j) = π′_j`. -/
theorem theorem_3_9 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) :
    (∃ π, M.DSEAS π) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.workerLE a.1 b.1) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.firmLE a.1 b.1) := by sorry

end StableFairRandom
