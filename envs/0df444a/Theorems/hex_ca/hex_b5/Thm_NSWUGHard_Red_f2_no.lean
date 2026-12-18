-- Prove2me | Theorems.hex_ca.hex_b5.Thm_NSWUGHard_Red_f2_no
-- name    : NSWUGHard.Red.f2_no
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:16.711737+00:00
-- url     : https://prove2.me/theorems/cab5c120-bd92-5a57-b0c8-e5ba899796b9
-- title:
--   NO case of Theorem 4.1 for the concrete reduction instance
-- statement:
--   Let $\varepsilon\in(0,1)$, $\tau\in(0,1]$ be rationals and $d\ge1$ such that the Mossel bound $\mathbb E_{p_\varepsilon}[\prod_jf(x^j)]\ge(\mathbb Ef)^4-\varepsilon$ holds for all $f:\{0,1,2\}^R\to[0,1]$ with degree-$d$ influences at most $\tau$. If $L$ is a bi-regular instance with $R\ge1$ labels and an edge in the NO case for $\delta=\varepsilon\tau^2/(8d)$, then the concrete reduction instance is a Family 2 instance in which every allocation giving $2n/3$ agents a large good valued $1/\varepsilon$ leaves the other agents total utility at most
--   $$\frac{65}{81}+3\varepsilon.$$
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), Theorem 4.1 and its proof (NO Case), pp. 17–19

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- NO case of Theorem 4.1 for the concrete reduction instance, given the Mossel bound for
`(ε, d, τ)`. -/
theorem f2_no (ε τ : ℚ) (d : ℕ) (hε0 : 0 < ε) (hε1 : ε < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hd : 1 ≤ d)
    (hM : ∀ (R : ℕ) (f : Cube 2 R → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      (∀ i : Fin R, degInfluence (q := 2) f d i ≤ (τ : ℝ)) →
      cubeExp (q := 2) f ^ 4 - (ε : ℝ) ≤
        ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, f (x j))
    (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (hNo : L.No ((ε * τ ^ 2 / (8 * d) : ℚ) : ℝ)) :
    fam2NoProp ε (L.cF2 ε (ε * τ ^ 2 / (8 * d))) := by sorry

end NSWUGHard.Red
