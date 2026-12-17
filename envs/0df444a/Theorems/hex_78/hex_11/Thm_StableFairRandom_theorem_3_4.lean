-- Prove2me | Theorems.hex_78.hex_11.Thm_StableFairRandom_theorem_3_4
-- name    : StableFairRandom.theorem_3_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:49:37.498488+00:00
-- url     : https://prove2.me/theorems/7811eece-2516-5b6e-8d6a-69ff4f8d898c
-- title:
--   Theorem 3.4 (Alkan–Gale) — worker-optimal AG-stable allocation; distributive lattice under size monotonicity
-- statement:
--   Consider an allocation problem $(I,J,(C_k)_{k\in I\cup J})$ in which every agent has a choice function $C_k$ on $\mathbb R^{A_k}_+$ with $C_k(x)_a\le q$ (the standing bound of Section 3.1). If every $C_k$ is continuous, persistent and consistent, there exists an AG-stable allocation $\pi^*$ that dominates all other AG-stable allocations in terms of the AG-preferences of the agents in $I$: $\pi^*_i\succeq^{AG}_i\pi_i$ for every AG-stable $\pi$ and every $i\in I$. Moreover, if every $C_k$ is additionally size-monotone, the set of all AG-stable allocations forms a distributive lattice under the orderings $(\succeq^{AG}_i)_{i\in I}$ and under $(\succeq^{AG}_j)_{j\in J}$.
--
--   Differences from the source:
--   - reading: The set of all AG-stable allocations forms a distributive lattice under the AG-preference orders of the two sides → `FormsDistribLattice` for the workers' unanimity order $\pi\le_I\pi' \iff \forall i,\ C_i(\pi_i\vee\pi'_i)=\pi'_i$, and separately for the firms' order $\le_J$: a `DistribLattice` structure on the set whose order is exactly that relation; reason: the paper's ordering by $(\succeq^{AG}_i)_{i\in I}$ is the unanimity order on the set (Alkan–Gale); a lattice is determined by its order. The fact that $\le_J$ is dual to $\le_I$ is not asserted, as the paper does not state it
--   - encoding: choice function $C:\mathbb R^E_+\to\mathbb R^E_+$ and its conditions → a function on $\mathbb R^E$ whose conditions all quantify over nonnegative inputs only; continuity is `ContinuousOn C ℝ^E_+`; reason: values off $\mathbb R^E_+$ are never used; sequential continuity on a metric space is `ContinuousOn`
--   - reading: the theorem's sentence names no bound on $C_k$ → hypotheses `0 < q` and `IsBoundedCF q` ($C_k(x)_a\le q$) for every agent; reason: Section 3.1 (p. 8) assumes $C_k(x)_a\le q$ for every $k$, $x$, $a$ for the whole subsection, and $q$ is the positive integer of Section 2.1
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Theorem 3.4, p. 9

import Mathlib
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale

namespace StableFairRandom

/-- **Theorem 3.4** (Alkan and Gale (2003); Imamura and Kawase, arXiv:2606.18574v2,
Theorem 3.4, p. 9). For any allocation problem `(I, J, (C_k))` where every agent `k ∈ I ∪ J`
has a continuous, persistent and consistent choice function `C_k` (with `C_k(x)_a ≤ q`, the
standing assumption of Section 3.1), there is an AG-stable allocation `π*` that dominates all
other AG-stable allocations in terms of the AG-preferences of the agents in `I`. Moreover, if
every `C_k` is also size-monotone, the set of all AG-stable allocations forms a distributive
lattice under the orderings `(⪰^AG_i)_{i ∈ I}` and under `(⪰^AG_j)_{j ∈ J}`.

**Formalization Note.** "`π*` dominates `π` for the agents in `I`" is `π*_i ⪰^AG_i π_i`
for every worker `i` (`N.workerLE π π*`). "Forms a distributive lattice under the orderings
`(⪰^AG_i)_{i ∈ I}`" is: the unanimity order `π ≤_I π′ ⟺ ∀ i, π′_i ⪰^AG_i π_i` is the order
of a distributive lattice structure on the set of AG-stable allocations; likewise for the
firms' unanimity order. The choice functions are arbitrary (not only the induced `C̃_k`). -/
theorem theorem_3_4 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : AGMarket I J) (q : ℕ) (hq : 0 < q)
    (hW : ∀ i, IsChoiceFunction (N.CW i) ∧ IsBoundedCF q (N.CW i) ∧
      IsContinuousCF (N.CW i) ∧ IsPersistentCF (N.CW i) ∧ IsConsistentCF (N.CW i))
    (hF : ∀ j, IsChoiceFunction (N.CF j) ∧ IsBoundedCF q (N.CF j) ∧
      IsContinuousCF (N.CF j) ∧ IsPersistentCF (N.CF j) ∧ IsConsistentCF (N.CF j)) :
    (∃ πs, N.IsAGStable πs ∧ ∀ π, N.IsAGStable π → N.workerLE π πs) ∧
    ((∀ i, IsSizeMonotoneCF (N.CW i)) → (∀ j, IsSizeMonotoneCF (N.CF j)) →
      FormsDistribLattice {π // N.IsAGStable π} (fun a b => N.workerLE a.1 b.1) ∧
      FormsDistribLattice {π // N.IsAGStable π} (fun a b => N.firmLE a.1 b.1)) := by sorry

end StableFairRandom
