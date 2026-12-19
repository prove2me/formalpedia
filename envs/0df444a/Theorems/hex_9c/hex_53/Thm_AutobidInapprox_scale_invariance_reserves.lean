-- Prove2me | Theorems.hex_9c.hex_53.Thm_AutobidInapprox_scale_invariance_reserves
-- name    : AutobidInapprox.scale_invariance_reserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:27.659717+00:00
-- url     : https://prove2.me/theorems/9c5379b4-2300-5110-8de9-612ef1f1d40a
-- title:
--   Scale invariance (Claim 2.3) with reserve prices and signals scaled along
-- statement:
--   This is Claim 2.3 (scale invariance) extended to instances with reserve prices (Remark 2.2) and signal reserves (Definition 3.16).
--
--   Let $I$ be an autobidding instance with values $v_{ij}$, item reserve prices $r_j$, signals $\mathrm{sig}_{ij}$ and multiplier bound $M$. Let $\eta>0$, and let $I'$ be the instance with values $\eta v_{ij}$, reserve prices $\eta r_j$, signals $\eta\,\mathrm{sig}_{ij}$ and the same $M$. Then for all multipliers $\boldsymbol m$ and allocations $\boldsymbol x$,
--   $$(\boldsymbol m,\boldsymbol x)\text{ is an autobidding equilibrium of }I\iff(\boldsymbol m,\boldsymbol x)\text{ is an autobidding equilibrium of }I'.$$
--
--   Bids, effective reserves $\max(r_j,\mathrm{sig}_{ij})$, second prices, values and payments are all multiplied by $\eta$. Every condition of the equilibrium definition is either unchanged or is a comparison between such quantities: top-bid and reserve-clearing conditions, the unsold-item clause, RoS and maximal pacing.
--
--   The NAND and NOT gadgets (Lemmas 3.8, 3.9, C.1, C.2) use reserve prices such as $1+3\varepsilon$, $1+2\varepsilon$ or $\gamma(1+\varepsilon)$, and the reduction scales them by a small $\eta$. Claim 2.3 as stated (values only) does not cover this. The present version justifies the paper's "we can again assume that the scaling factor satisfies $\eta=1$", with reserves scaled along with values.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Claim 2.3 and Remark 2.2 (p. 8), Definition 3.16 (p. 17); used in the proofs of Lemmas 3.8, 3.9 (Section A.2, 'under a scaling factor eta = 1'), C.1, C.2

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Scale invariance with reserve prices** (Claim 2.3 of arXiv:2602.09110v1, p. 8, extended to the
reserve prices of Remark 2.2 and the signals of Definition 3.16). If every value, every reserve
price and every signal of `I` is multiplied by the same `η > 0` (keeping `M`), then `(m, x)` is an
autobidding equilibrium of `I` if and only if it is one of the rescaled instance. This is the form of
Claim 2.3 needed for the `η`-scaled gadgets of Lemmas 3.8, 3.9, C.1 and C.2, which carry reserve
prices. -/
theorem scale_invariance_reserves {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (η : ℝ) (hη : 0 < η) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsEquilibrium m x ↔
      ({ val := fun i j => η * I.val i j, M := I.M, reserve := fun j => η * I.reserve j,
         signal := fun i j => η * I.signal i j } : Instance N S).IsEquilibrium m x := by sorry

end AutobidInapprox
