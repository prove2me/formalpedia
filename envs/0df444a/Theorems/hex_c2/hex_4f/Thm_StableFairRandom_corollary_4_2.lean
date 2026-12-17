-- Prove2me | Theorems.hex_c2.hex_4f.Thm_StableFairRandom_corollary_4_2
-- name    : StableFairRandom.corollary_4_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:24.068855+00:00
-- url     : https://prove2.me/theorems/c24f2bff-1948-5354-8c01-f2d17fdaffab
-- title:
--   Corollary 4.2 — ordinal reports identify the doubly-strong ex ante stable set and its lattice
-- statement:
--   Fix a profile of ordinal reports induced by M♮-concave valuations: a true market $(I,J,(v_k))$ with the standing assumptions, each agent reporting the weak order of $v_k$ on $\{0,\dots,q\}^{A_k}$. Then (1) all compatible valuation profiles induce the same set of doubly-strong ex ante stable allocations; (2) all compatible profiles induce the same AG-preference orders $\succeq^{AG}_k$ on $\mathbb R^{A_k}_+$ (the common induced orders); (3) this set is nonempty; and (4) it forms a distributive lattice under the common induced AG-preference orders on the two sides (workers' unanimity order and firms' unanimity order).
--
--   Differences from the source:
--   - reading: 'the common induced AG-preference orders' → an explicit clause: every compatible profile's $\succeq^{AG}_k$ agrees with the true profile's on $\mathbb R^{A_k}_+$; the lattice is stated for those orders; reason: the phrase presupposes that the orders are common; the proof derives it (p. 16)
--   - reading: 'a profile of ordinal reports induced by M♮-concave valuations' → the reports of a true market `M` with the standing assumptions and M♮-concave valuations; compatibility is `Market.CompatibleWith M`; reason: Section 4.1 defines reports as those induced by the true valuations; the true profile is itself compatible
--   - reading: The common doubly-strong ex ante stable set forms a distributive lattice under the AG-preference orders of the two sides → `FormsDistribLattice` for the workers' unanimity order $\pi\le_I\pi' \iff \forall i,\ C_i(\pi_i\vee\pi'_i)=\pi'_i$, and separately for the firms' order $\le_J$: a `DistribLattice` structure on the set whose order is exactly that relation; reason: the paper's ordering by $(\succeq^{AG}_i)_{i\in I}$ is the unanimity order on the set (Alkan–Gale); a lattice is determined by its order. The fact that $\le_J$ is dual to $\le_I$ is not asserted, as the paper does not state it
--   - encoding: bundle $x_k = x|_{A_k}$ with $A_i=\{i\}\times J$, $A_j=I\times\{j\}$ → worker bundle = row `x i : J → ℤ`, firm bundle = column `col x j : I → ℤ`; reason: the paper identifies $A_k$ with $k$'s potential partners (p. 5); same instances
--   - encoding: concave closure $\bar v(z)=\max\{E_\mu[v(X)] : \mu\in\Delta(\mathrm{dom}\,v), E_\mu[X]=z\}$, $-\infty$ if no lottery (eq. (1)) → `ConstrainedTrading.concaveExt v z`, an `EReal` supremum over finite convex representations of $z$ by integer points; reason: dom $v$ is finite, so the supremum is attained and equals the maximum; both are $-\infty$ off conv dom $v$
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Corollary 4.2, p. 16

import Mathlib
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0c.hex_2b.Def_StableFairRandom_AlkanGale
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Definitions.hex_59.hex_02.Def_StableFairRandom_Reports

namespace StableFairRandom

/-- **Corollary 4.2** (Imamura and Kawase, arXiv:2606.18574v2, Corollary 4.2, p. 16). Fix a
profile of ordinal reports induced by M♮-concave valuations (the true market `M`). All
compatible valuation profiles induce the same set of doubly-strong ex ante stable
allocations. This set is nonempty and forms a distributive lattice under the common induced
AG-preference orders on the two sides.

**Formalization Note.** The reports are those of a true market `M` with the standing
assumptions and M♮-concave valuations; `M'.CompatibleWith M` is Section 4.1's compatibility
(same `q`, M♮-concave, `dom ⊆ {0,…,q}^{A_k}`, `u_k(0) = 0`, same weak order on
`{0,…,q}^{A_k}`). The conclusion has four parts: (1) any two compatible profiles have the same
doubly-strong ex ante stable set; (2) the induced AG-preference orders are common to all
compatible profiles (every compatible profile's `⪰^AG_k` agrees with the true one's on
`ℝ^{A_k}_+`) — the presupposition of "the common induced AG-preference orders"; (3) the set is
nonempty; (4) it forms a distributive lattice under the workers' and under the firms' unanimity
orders of these common AG-preferences (taken from `M`, itself compatible with its own
reports). -/
theorem corollary_4_2 {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Market I J) (hM : M.IsValid) (hMN : M.IsMNat) :
    (∀ M₁ M₂ : Market I J, M₁.CompatibleWith M → M₂.CompatibleWith M →
      ∀ π, M₁.DSEAS π ↔ M₂.DSEAS π) ∧
    (∀ M₁ : Market I J, M₁.CompatibleWith M →
      (∀ i (x x' : J → ℝ), 0 ≤ x → 0 ≤ x' →
        (AGPref (M₁.agMarket.CW i) x x' ↔ AGPref (M.agMarket.CW i) x x')) ∧
      (∀ j (x x' : I → ℝ), 0 ≤ x → 0 ≤ x' →
        (AGPref (M₁.agMarket.CF j) x x' ↔ AGPref (M.agMarket.CF j) x x'))) ∧
    (∃ π, M.DSEAS π) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.workerLE a.1 b.1) ∧
    FormsDistribLattice {π // M.DSEAS π} (fun a b => M.agMarket.firmLE a.1 b.1) := by sorry

end StableFairRandom
