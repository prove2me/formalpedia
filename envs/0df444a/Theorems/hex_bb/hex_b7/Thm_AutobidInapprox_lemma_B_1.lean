-- Prove2me | Theorems.hex_bb.hex_b7.Thm_AutobidInapprox_lemma_B_1
-- name    : AutobidInapprox.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:24.076199+00:00
-- url     : https://prove2.me/theorems/bbb762e0-e810-544c-889c-db80341adda9
-- title:
--   Lemma B.1 — the reserve price gadget forces multipliers 1 and 2 (corrected: r > 0, M > 2)
-- statement:
--   Consider the instance of Table 6 with $r>0$, target value $v\ge0$ and multiplier bound $M>2$: Autobidder 1 values (Item 1, Item 2, target item) at $(0,2r,r)$, Autobidder 2 at $(r/2,r,r/2)$, the target autobidder at $(0,0,v)$. In every autobidding equilibrium the multiplier of Autobidder 1 is $1$ and that of Autobidder 2 is $2$; consequently the highest bid of Autobidders 1 and 2 on the target item is exactly $r$, which is what a reserve price $r$ on the target item would impose.
--
--   Differences from the source:
--   - correction: no bound on M is stated (the conclusion m₂ = 2 needs M ≥ 2) → hypothesis 2 < M; reason: for M = 2 the lemma is false: with r = 1, v = 10, m = (1.5, 2, 2), Autobidder 1 wins Item 2 at price 2 = its value, Autobidder 2 wins Item 1 at price 0 and sits at M, the target autobidder wins the target item at price 1.5; this is an equilibrium with m₁ ≠ 1. For M < 2 the value m₂ = 2 is not even allowed. The proof's step 'Autobidder 2 would select a multiplier above 2, otherwise its RoS constraint is not binding' needs M > 2. Excluded cases: M ≤ 2
--   - reading: "This is equivalent to having a reserve price of r attached to the target item" → max(m₁·r, m₂·r/2) = r: the auxiliary autobidders' highest bid on the target item is exactly r; reason: the informal equivalence is that the target autobidder faces a competing bid of exactly r on the target item
--   - correction: r unrestricted in Table 6 → 0 < r; reason: at r = 0 every auxiliary value is 0, so equilibria do not force multipliers 1 and 2. Excluded case: r = 0
--   - reading: v unrestricted in Table 6 → 0 ≤ v; reason: values are nonnegative by the standing model assumptions
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma B.1 and Table 6, p. 37 (PDF 39)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma B.1** (arXiv:2602.09110v1, p. 37; corrected: `r > 0`, `M > 2`). In any autobidding equilibrium
of the instance of Table 6 (reserve value `r > 0`, target value `v ≥ 0`, multiplier bound `M > 2`),
the multiplier of Autobidder 1 is `1` and the multiplier of Autobidder 2 is `2`. Equivalently to a
reserve price `r` on the target item: the highest bid of Autobidders 1 and 2 on the target item is
exactly `r`. -/
theorem lemma_B_1 (r v M : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hM : 2 < M) (m : Fin 3 → ℝ)
    (x : Fin 3 → Fin 3 → ℝ) (heq : (reserveGadget r v M).IsEquilibrium m x) :
    m 0 = 1 ∧ m 1 = 2 ∧ max (m 0 * r) (m 1 * (r / 2)) = r := by sorry

end AutobidInapprox
