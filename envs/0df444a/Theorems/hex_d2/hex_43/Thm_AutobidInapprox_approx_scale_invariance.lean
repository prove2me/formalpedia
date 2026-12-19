-- Prove2me | Theorems.hex_d2.hex_43.Thm_AutobidInapprox_approx_scale_invariance
-- name    : AutobidInapprox.approx_scale_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:39:05.934243+00:00
-- url     : https://prove2.me/theorems/d2436157-0d5d-5173-9086-22d3ab9267d5
-- title:
--   Scale invariance (Claim 2.3) for $\beta$-approximate equilibria
-- statement:
--   This is the scale invariance of Claim 2.3, stated for the $\beta$-approximate autobidding equilibria of Definition 2.5.
--
--   Let $I$ be an autobidding instance with values $v_{ij}$, let $\eta>0$, and let $I'$ be the instance obtained by rescaling every value to $\eta v_{ij}$, keeping the multiplier bound $M$. Then for every $\beta\in\mathbb R$, multipliers $\boldsymbol m$ and allocation $\boldsymbol x$:
--   $$(\boldsymbol m,\boldsymbol x)\ \text{is a }\beta\text{-approximate equilibrium of } I\iff(\boldsymbol m,\boldsymbol x)\ \text{is a }\beta\text{-approximate equilibrium of } I' .$$
--
--   Every condition of Definition 2.5 is a comparison between quantities that are homogeneous of degree one in the values. Bids $m_iv_{ij}$, second prices $\max_{i'\ne i}m_{i'}v_{i'j}$, collected values and payments are all multiplied by $\eta$.
--
--   This is what makes the $\eta$-scaled gadgets of Lemmas 3.6, 3.8 and 3.9 behave identically under approximate equilibria. That is the first step of Remark 2.7, the remark that the Section 3 reduction carries over to approximate equilibria.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Claim 2.3 (p. 8) applied to Definition 2.5 (p. 9), as needed for Remark 2.7

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Scale invariance of approximate equilibria** (Claim 2.3 of arXiv:2602.09110v1, p. 8, for the
`β`-approximate equilibria of Definition 2.5, as used by Remark 2.7). If `I'` is obtained from `I`
by rescaling each value by `η > 0`, then `(m, x)` is a `β`-approximate autobidding equilibrium of
`I` if and only if it is one of `I'`. -/
theorem approx_scale_invariance {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (η : ℝ) (hη : 0 < η) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsApproxEquilibrium β m x ↔ (I.scale η).IsApproxEquilibrium β m x := by sorry

end AutobidInapprox
