-- Prove2me | Theorems.hex_90.hex_3f.Thm_DiffusionBanner_myerson_lemma
-- name    : DiffusionBanner.myerson_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:18.7426+00:00
-- url     : https://prove2.me/theorems/903f7cbf-bb3e-57b1-ad47-d3d1ee548282
-- title:
--   Myerson's lemma as recalled — payment (7) is the unique truthful payment, up to a shift, for a monotone allocation
-- statement:
--   Fix a bidder $i$ and the others' bids $b_{-i}$, and let $x$ be any allocation rule such that $z\mapsto x_i(z,b_{-i})$ is monotone non-decreasing on $[0,\infty)$. Then:
--
--   1. **(existence)** under the payment rule (7), $p_i(b_i,b_{-i}) = b_i\,x_i(b_i,b_{-i}) - \int_0^{b_i}x_i(z,b_{-i})\,dz$, truthful bidding is dominant for bidder $i$: for every type $m\ge0$ and every bid $b'\ge0$, $m\,x_i(m,b_{-i}) - p_i(m,b_{-i}) \ge m\,x_i(b',b_{-i}) - p_i(b',b_{-i})$;
--   2. **(uniqueness up to a constant shift)** every payment rule $p'$ under which truthful bidding is dominant for bidder $i$ against $b_{-i}$ satisfies $p'_i(z,b_{-i}) = p_i(z,b_{-i}) + C$ for all $z\ge0$, for a constant $C$ depending only on $i$ and $b_{-i}$.
--
--   Differences from the source:
--   - generalization: monotone allocation for every bidder and every b_{-i}, with existence and uniqueness of the payment rule for the mechanism → hypothesis and both conclusions for one bidder i and one profile b_{-i}; reason: quantifying over i and b_{-i} gives the mechanism-wide statement
--   - generalization: others' bids b_{-i} ∈ ℝ≥0 → arbitrary real others' bids; reason: the per-slice statement never uses their sign; ℝ≥0 is a special case
--   - generalization: the allocation rule of a mechanism (here an expected alignment in [0,1]) → an arbitrary real-valued allocation rule x; reason: the lemma uses only monotonicity in the own bid; the paper's allocations are instances
--   - reading: unique payment rule "up to a constant shift" → there is C with p'_i(z, b_{-i}) = p_i(z, b_{-i}) + C for all own bids z ≥ 0, C depending on (i, b_{-i}); reason: the page does not say on what the constant may depend; in Myerson's lemma it is a function of (i, b_{-i}), and own bids range over ℝ≥0 (p. 9)
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.5.1, p. 11

import Mathlib
import Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism

namespace DiffusionBanner

open Function

/-- **Myerson's lemma, as recalled** (Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based
Auctions for Multi-Winner Banner Ads*, arXiv:2610.14473v1, Section 3.5.1, Myerson's lemma
(Myerson 1981), as recalled, p. 11).

Fix bidder `i` and the others' bids `b_{-i}` (the coordinates of `b` other than `i`). If the
allocation `z ↦ x_i(z, b_{-i})` is monotone non-decreasing on `[0, ∞)`, then
(existence) the payment rule (7) makes truthful bidding a dominant strategy for bidder `i`:
`m·x_i(m, b_{-i}) − p_i(m, b_{-i}) ≥ m·x_i(b', b_{-i}) − p_i(b', b_{-i})` for all `m, b' ≥ 0`; and
(uniqueness up to a constant shift) every payment rule `p'` with this property satisfies
`p'_i(z, b_{-i}) = p_i(z, b_{-i}) + C` for all `z ≥ 0`, with a constant `C` depending only on
`i` and `b_{-i}`.

**Formalization Note.**
* Per-slice form: monotonicity is assumed, and both conclusions are drawn, for one bidder `i`
  and one profile `b_{-i}`; this implies the mechanism-wide statement (monotone for every `i` and
  `b_{-i}` ⇒ `IsTruthful x (myersonPayment x)`, and every truthful `p'` agrees with (7) up to a
  shift `C(i, b_{-i})`).
* Own bids and types range over `ℝ≥0` (as `0 ≤ m`, `0 ≤ b'`, `0 ≤ z`); the others' bids are
  arbitrary reals (the paper's `ℝ≥0` is a special case).
* The allocation `x` is an arbitrary real-valued rule; no integrability is assumed (a monotone
  function is interval integrable). The competing payment `p'` is an arbitrary function. -/
theorem myerson_lemma {n : ℕ} (x : (Fin n → ℝ) → Fin n → ℝ) (i : Fin n) (b : Fin n → ℝ)
    (hmono : MonotoneOn (fun z => x (update b i z) i) (Set.Ici 0)) :
    IsTruthfulAt x (myersonPayment x) i b ∧
      ∀ p' : (Fin n → ℝ) → Fin n → ℝ, IsTruthfulAt x p' i b →
        ∃ C : ℝ, ∀ z : ℝ, 0 ≤ z →
          p' (update b i z) i = myersonPayment x (update b i z) i + C := by sorry

end DiffusionBanner
