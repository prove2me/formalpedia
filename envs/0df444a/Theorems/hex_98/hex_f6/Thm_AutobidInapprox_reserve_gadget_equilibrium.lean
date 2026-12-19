-- Prove2me | Theorems.hex_98.hex_f6.Thm_AutobidInapprox_reserve_gadget_equilibrium
-- name    : AutobidInapprox.reserve_gadget_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:35.568001+00:00
-- url     : https://prove2.me/theorems/98f66be1-aae9-5f03-96a1-339d366f643b
-- title:
--   The Table 6 reserve gadget has an equilibrium in which the target autobidder pays exactly $r$
-- statement:
--   This is the existence half of the reserve price gadget of Li and Tang (Table 6, Lemma B.1). Lemma B.1 shows that every equilibrium has multipliers $1$ and $2$ for the two auxiliary autobidders; here we exhibit such an equilibrium, in which the gadget really charges the target autobidder the simulated reserve price.
--
--   Consider the instance of Table 6 with $r>0$, target value $v\ge r$ and multiplier bound $M>2$:
--
--   | | Item 1 | Item 2 | Target item |
--   |---|---|---|---|
--   | Autobidder 1 | $0$ | $2r$ | $r$ |
--   | Autobidder 2 | $r/2$ | $r$ | $r/2$ |
--   | Target autobidder | $0$ | $0$ | $v$ |
--
--   Take multipliers $\boldsymbol m=(1,2,M)$ and the allocation in which
--   1. Autobidder 2 wins item 1;
--   2. Autobidders 1 and 2 each win half of item 2; and
--   3. the target autobidder wins the target item.
--
--   Then $(\boldsymbol m,\boldsymbol x)$ is an autobidding equilibrium, and the target autobidder pays exactly
--   $$p=\max\{1\cdot r,\ 2\cdot r/2\}=r .$$
--   The two auxiliary autobidders meet their RoS constraints with equality: Autobidder 1 gets value $r$ for payment $r$, and Autobidder 2 gets value $r/2+r/2$ for payment $r$. This is the sense in which the gadget is "equivalent to having a reserve price of $r$ attached to the target item".
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B, Table 6 and Lemma B.1 (p. 37), after Li and Tang [2024]

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

namespace AutobidInapprox

/-- **The reserve price gadget has an equilibrium charging the reserve** (arXiv:2602.09110v1,
Table 6 and Lemma B.1, p. 37). For `r > 0`, `v ≥ r` and `M > 2`, the multipliers `(1, 2, M)`
(Autobidder 1, Autobidder 2, target autobidder) together with the allocation in which Autobidder 2
wins item 1, Autobidders 1 and 2 split item 2 equally, and the target autobidder wins the target
item, form an autobidding equilibrium; the target autobidder pays exactly the simulated reserve
price `r`. -/
theorem reserve_gadget_equilibrium (r v M : ℝ) (hr : 0 < r) (hv : r ≤ v) (hM : 2 < M) :
    ∃ x : Fin 3 → Fin 3 → ℝ, (reserveGadget r v M).IsEquilibrium ![1, 2, M] x ∧ x 2 2 = 1 ∧
      (reserveGadget r v M).price ![1, 2, M] 2 2 = r := by sorry

end AutobidInapprox
