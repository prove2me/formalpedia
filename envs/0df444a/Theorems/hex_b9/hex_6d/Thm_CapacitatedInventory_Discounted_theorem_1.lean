-- Prove2me | Theorems.hex_b9.hex_6d.Thm_CapacitatedInventory_Discounted_theorem_1
-- name    : CapacitatedInventory.Discounted.theorem_1
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:29:58.666422+00:00
-- url     : https://prove2.me/theorems/b96d62a2-fa2f-4d24-8dd8-a1b303721f27
-- title:
--   Theorem 1 — every policy has finite cost, $O(|x|^p)$ uniformly over policies (corrected: printed typo restored to $O(|x|^p)$)
-- statement:
--   Throughout, $b>0$ is the production capacity, $c\ge 0$ the unit order cost, $0<\alpha<1$ the discount factor, $G$ the one-period expected cost of the post-order inventory level, and the demands $D_0, D_1, \dots$ are i.i.d. copies of a nonnegative demand $D$ with a density. The standing assumptions are Assumptions 1–3 of the paper: $G(y)\to\infty$ and $cy+G(y)\to\infty$ as $|y|\to\infty$; $G$ is $C^1$, nonnegative and convex; $G(y)=O(|y|^p)$ for a positive integer $p$; and $D$ has finite moments of all orders up to $p$.
--
--   Under these assumptions there is a constant $K$ such that, for every policy sequence $\bar\delta$ and every initial inventory $x\in\mathbb R$, the expected discounted cost satisfies
--   $$B(x\mid\bar\delta)\le K\,\big(1+|x|^p\big).$$
--   In particular every feasible policy sequence has finite expected discounted cost, and $B(x\mid\bar\delta) = O(|x|^p)$ as $|x|\to\infty$.
--
--   This bound makes the expected costs and the value functions of the model finite and of polynomial growth; it is what makes $\mathbb E\,v_\infty(y-D)$ finite in Theorem 4(b) and the cycle cost $H$ finite in Section 5.
--
--   Differences from the source:
--   - correction: printed 'B(x | δ̄) = (|x|)^ρ) for all policy sequences δ̄' (a symbol is missing) → B(x | δ̄) = O(|x|^p); reason: typo; the lead-in 'every feasible policy has finite expected cost', the proof's bound EG(y_t) ≤ A + 2^{p-1}B(|x|^p + Ĉ_p t^p), and the later use 'v_∞(x) = O(|x|^p) by Theorem 1' (proof of Theorem 4(b)) fix the reading
--   - generalization: for each policy sequence δ̄, B(x | δ̄) = O(|x|^p) as |x| → ∞ → one constant K for all policy sequences and all x ∈ ℝ: B(x | δ̄) ≤ K(1 + |x|^p); reason: the proof's constants A, B, Ĉ_p do not depend on δ̄; the bound at every x also gives the finiteness the lead-in asserts; it implies the per-policy O(|x|^p) claim
--   - encoding: B(x | δ̄) = E limsup_t Σ_{i≤t} α^i [c(y_i − x_i) + G(y_i)], a real number → the [0,∞]-valued integral of the infinite sum Σ_t α^t max(c(y_t − x_t) + G(y_t), 0); reason: the terms are nonnegative for feasible policies (c ≥ 0, y_t ≥ x_t, G ≥ 0), so the lim sup is the infinite sum and the max changes nothing
-- source:
--   Federgruen & Zipkin (1986), An Inventory Model with Limited Production Capacity and Uncertain Demands II. The Discounted-Cost Criterion, Math. Oper. Res. 11(2) 208-215, doi:10.1287/moor.11.2.208 (published version), p. 210 (PDF p. 3), Theorem 1 (printed 'B(x | δ̄) = (|x|)^ρ)'); lead-in p. 209 (PDF p. 2)

import Mathlib
import Definitions.hex_10.hex_11.Def_CapacitatedInventory_Discounted_Model

open MeasureTheory
open scoped ENNReal

namespace CapacitatedInventory.Discounted

/-- **Theorem 1** (Federgruen–Zipkin 1986, p. 210; printed `B(x | δ̄) = (|x|)^ρ)`, read as
`O(|x|^ρ)`). Under the standing assumptions and capacity `b > 0`, there is one constant `K` such
that every policy sequence `π` has expected discounted cost `B(x | π) ≤ K (1 + |x|^p)` at every
initial inventory `x`; in particular every policy sequence has finite cost and
`B(x | π) = O(|x|^p)`. -/
theorem theorem_1 (M : Data) (hM : M.Standing) (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, ∀ π : ℕ → ℝ → ℝ, IsPolicySeq b π → ∀ x : ℝ,
      cost M π x ≤ ENNReal.ofReal (K * (1 + |x| ^ M.p)) := by sorry

end CapacitatedInventory.Discounted
