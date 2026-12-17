-- Prove2me | Theorems.hex_70.hex_0a.Thm_StableFairRandom_corollary_4_5
-- name    : StableFairRandom.corollary_4_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:56.921583+00:00
-- url     : https://prove2.me/theorems/700a7ef4-927c-5286-b8dc-67c305da3ac6
-- title:
--   Corollary 4.5 — matroid-responsive markets: stable set from reports, utility-preserving and ex post stable lotteries
-- statement:
--   Suppose each agent $k$ has a matroid-responsive valuation $v_k$ (binary model, acceptable pairs $A\subseteq I\times J$, matroid $F_k$ of acceptable partner sets, nonnegative weights) and reports the induced weak order $\succsim_k$ over partners and the outside option, with the matroid constraint given. Then:
--
--   (i) The set of doubly-strong ex ante stable fractional allocations is nonempty and forms a distributive lattice under the common induced AG-preference orders (every consistent weight profile induces the same $\succeq^{AG}_k$ on $\mathbb R^{A_k}_+$). It depends only on these reports and constraints (any two consistent weight profiles give the same set), equivalently on their induced profile of deterministic choice correspondences (any matroid-responsive market with the same order-defined choice correspondences $C_k$ has the same set).
--
--   (ii) For every such allocation $\pi$, every lottery $\lambda\in\Delta(M)$ inducing $\pi$ satisfies $\sum_{X\in M}\lambda_X v^{w_k}_k(X_k)=\bar v^{w_k}_k(\pi_k)$ for all $k\in I\cup J$, for every consistent weight profile $w=(w_k)$.
--
--   (iii) Every such allocation $\pi$ is induced by some lottery $\lambda\in\Delta(M)$, and every lottery inducing $\pi$ is supported on deterministic allocations that are stable under every consistent weight profile.
--
--   Differences from the source:
--   - reading: binary model with acceptable pairs $A\subseteq I\times J$ and omitted pairs constrained to zero → the Section 2 market with $q=1$ on all of $I\times J$, valuations $v^{w_k}_k$ that are $-\infty$ on any bundle outside $F_k$; $F_k$ consists of sets of acceptable partners, which forces omitted pairs to zero; reason: the page says the stability and fairness definitions 'apply directly' with $q=1$; at an omitted pair every stability and fairness clause holds or fails exactly as when the pair is absent
--   - reading: 'depends only on these reports and constraints, equivalently on their induced profile of deterministic choice correspondences' → two clauses: equal sets for any two consistent weight profiles; equal sets for any valid matroid-responsive market with the same order-defined $C_k$ for every agent; reason: one clause per formulation on the page
--   - reading: 'the common induced AG-preference orders' → explicit clause: every consistent profile's $\succeq^{AG}_k$ equals the true profile's on $\mathbb R^{A_k}_+$; the lattice is stated for the true profile's orders; reason: the phrase presupposes the orders are common (p. 19)
--   - reading: The doubly-strong ex ante stable set forms a distributive lattice under the AG-preference orders of the two sides → `FormsDistribLattice` for the workers' unanimity order $\pi\le_I\pi' \iff \forall i,\ C_i(\pi_i\vee\pi'_i)=\pi'_i$, and separately for the firms' order $\le_J$: a `DistribLattice` structure on the set whose order is exactly that relation; reason: the paper's ordering by $(\succeq^{AG}_i)_{i\in I}$ is the unanimity order on the set (Alkan–Gale); a lattice is determined by its order. The fact that $\le_J$ is dual to $\le_I$ is not asserted, as the paper does not state it
--   - encoding: lottery $\lambda\in\Delta(M)$ and $\sum_x\lambda_x v_k(x_k)$ → finitely supported `lam : (I → J → ℤ) →₀ ℝ`, nonnegative with total weight 1 and support in the feasible allocations; expected utility in `EReal`; reason: Lean convention; every distribution on the finite set $M$ is such a function and conversely
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Corollary 4.5, p. 19

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Definitions.hex_d0.hex_00.Def_StableFairRandom_MatroidModel

namespace StableFairRandom

/-- **Corollary 4.5** (Imamura and Kawase, arXiv:2606.18574v2, Corollary 4.5, p. 19). Suppose
each agent `k` has a matroid-responsive valuation `v_k` and reports the induced weak order
`≿_k` over partners and the outside option, with the matroid constraint given. Then:
(i) the set of doubly-strong ex ante stable fractional allocations is nonempty and forms a
distributive lattice under the common induced AG-preference orders; it depends only on the
reports and constraints, equivalently on their induced profile of deterministic choice
correspondences; (ii) for every such `π`, every lottery `λ ∈ Δ(M)` inducing `π` satisfies
`Σ_X λ_X v^{w_k}_k(X_k) = v̄^{w_k}_k(π_k)` for every `k` and every consistent weight profile
`w`; (iii) every such `π` is induced by some lottery `λ ∈ Δ(M)`, and every lottery inducing
`π` is supported on deterministic allocations that are stable under every consistent weight
profile.

**Formalization Note.** The binary model is the general market with `q = 1`
(`MatroidMarket.toMarket`): omitted pairs are forced to zero because each `F_k` consists of
sets of acceptable partners, so stability, fairness and `Δ(M)` are the Section 2 notions.
"Depends only on these reports and constraints" is: any two consistent weight profiles give
the same doubly-strong ex ante stable set; "equivalently on their induced profile of
deterministic choice correspondences" is: any matroid-responsive market whose order-defined
choice correspondences `C_k` coincide with these for every agent has the same set. "Common
induced AG-preference orders" is: every consistent profile induces the same `⪰^AG_k` on
`ℝ^{A_k}_+` as the true weights. -/
theorem corollary_4_5 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (MM : MatroidMarket I J) (hMM : MM.IsValid) :
    ((∃ π, MM.trueMarket.DSEAS π) ∧
      FormsDistribLattice {π // MM.trueMarket.DSEAS π}
        (fun a b => MM.trueMarket.agMarket.workerLE a.1 b.1) ∧
      FormsDistribLattice {π // MM.trueMarket.DSEAS π}
        (fun a b => MM.trueMarket.agMarket.firmLE a.1 b.1) ∧
      (∀ w, MM.IsConsistentProfile w →
        (∀ i (x x' : J → ℝ), 0 ≤ x → 0 ≤ x' →
          (AGPref ((MM.toMarket w).agMarket.CW i) x x' ↔
            AGPref (MM.trueMarket.agMarket.CW i) x x')) ∧
        (∀ j (x x' : I → ℝ), 0 ≤ x → 0 ≤ x' →
          (AGPref ((MM.toMarket w).agMarket.CF j) x x' ↔
            AGPref (MM.trueMarket.agMarket.CF j) x x'))) ∧
      (∀ w w', MM.IsConsistentProfile w → MM.IsConsistentProfile w' →
        ∀ π, (MM.toMarket w).DSEAS π ↔ (MM.toMarket w').DSEAS π) ∧
      (∀ MM' : MatroidMarket I J, MM'.IsValid →
        (∀ i X, MM'.choiceW i X = MM.choiceW i X) → (∀ j X, MM'.choiceF j X = MM.choiceF j X) →
        ∀ π, MM'.trueMarket.DSEAS π ↔ MM.trueMarket.DSEAS π)) ∧
    (∀ π, MM.trueMarket.DSEAS π → ∀ lam, MM.trueMarket.IsLottery lam → Induces lam π →
      ∀ w, MM.IsConsistentProfile w → (MM.toMarket w).UtilityPreserving lam π) ∧
    (∀ π, MM.trueMarket.DSEAS π →
      (∃ lam, MM.trueMarket.IsLottery lam ∧ Induces lam π) ∧
      ∀ lam, MM.trueMarket.IsLottery lam → Induces lam π →
        ∀ w, MM.IsConsistentProfile w → (MM.toMarket w).IsExPostStable lam) := by sorry

end StableFairRandom
