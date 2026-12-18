-- Prove2me | Theorems.hex_9b.hex_7c.Thm_KDistinctLB_claim_6_4
-- name    : KDistinctLB.claim_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:46.464984+00:00
-- url     : https://prove2.me/theorems/9b7caf4a-b5e2-58ec-8cb6-ecf2625012f1
-- title:
--   Claim 6.4 — splitting off $i$: $\|\Upsilon^{\partial i}_{\mu_2}\phi\|\le\|\Upsilon^+_{\mu_1}\phi\|$
-- statement:
--   Let $\mu_2$ be a highlighted partition and let $\mu_1$ be obtained from $\mu_2$ by splitting off $i$ from its highlighted block. Then for every $\phi\in\mathcal X$,
--   $$\|\Upsilon^{\partial i}_{\mu_2}\phi\|\le\|\Upsilon^+_{\mu_1}\phi\| ,$$
--   where the operators are those of the relaxed problem and the knowledge system of Definition 6.1.
--
--   **Formalization Note** The per-type operators $\Upsilon^\triangle_\mu$ of the relaxed problem do not depend on the collection; the statement is made inside an arbitrary collection containing $\mu_1,\mu_2$ with positive probabilities.
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: Υ^△_μ of a single highlighted partition → the per-type operator of the relaxed problem on any collection containing μ₁, μ₂ with positive probabilities; reason: p'_{μ,z↑μ} = q^{−|μ|} for every such collection, so the operators coincide
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 35, Claim 6.4

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Claim 6.4** (arXiv:2604.05133v2, p. 35). If the highlighted partition `μ₁` is obtained from
`μ₂` by splitting off `i`, then `‖Υ^{∂i}_{μ₂}ϕ‖ ≤ ‖Υ⁺_{μ₁}ϕ‖` for all `ϕ ∈ X` (the per-type
operators of the relaxed problem on any collection containing `μ₁`, `μ₂` with positive
probabilities). -/
theorem claim_6_4 {n q : ℕ} [NeZero q] (Mc : Finset (HPart n)) (pM : Mc → ℝ)
    (hpos : ∀ μ, 0 < pM μ) (μ₂ μ₁ : Mc) (i : Fin n) (hhl : IsHighlighted μ₂.1)
    (hs : IsSplitOff μ₂.1 μ₁.1 i) (φ : EuclideanSpace ℂ (Inp n q)) :
    ‖app ((hlProblem (q := q) Mc pM).knowOpT (Ldel (hlKS Mc) i) μ₂) φ‖ ≤
      ‖app ((hlProblem (q := q) Mc pM).knowOpT (hlKS Mc) μ₁) φ‖ := by sorry

end KDistinctLB
