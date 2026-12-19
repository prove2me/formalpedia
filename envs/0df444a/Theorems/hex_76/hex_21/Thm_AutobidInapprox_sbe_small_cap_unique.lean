-- Prove2me | Theorems.hex_76.hex_21.Thm_AutobidInapprox_sbe_small_cap_unique
-- name    : AutobidInapprox.sbe_small_cap_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:27:13.349475+00:00
-- url     : https://prove2.me/theorems/7621b553-1bdb-5ae8-abbb-72cb3ed852f4
-- title:
--   Price-of-anarchy instance with $M\varepsilon<1$: unique equilibrium $m=(M,M)$ with revenue $M\varepsilon$
-- statement:
--   Fix $0<\varepsilon\le1$ and a multiplier cap $M\ge1$ with $M\varepsilon<1$. Consider two autobidders and two items with values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, and no reserve prices. This instance has exactly one autobidding equilibrium (Definition 2.1):
--
--   $$
--   m=(M,M),\qquad x=\begin{pmatrix}1&0\\0&1\end{pmatrix},
--   $$
--
--   so each autobidder wins the item it values most and sits at the multiplier cap. Its revenue is
--
--   $$
--   \mathrm{Rev}(m,x)=M\varepsilon .
--   $$
--
--   Both autobidders are pinned at the cap for the same reason: each pays strictly less than the value it receives (autobidder $0$ pays $0$, autobidder $1$ pays $M\varepsilon<1$), so the maximal-pacing condition forces its multiplier up to $M$. In this small-cap regime the equilibrium is optimal (welfare $2$), but its revenue $M\varepsilon$ is below $1$, that is, less than half the optimal welfare. This contrasts with the large-cap regime $M\varepsilon>1$ of Proposition 2.6, where every equilibrium has welfare only $1+\varepsilon$ but revenue at least $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Unique equilibrium of the price-of-anarchy instance under a small cap** (Definition 2.1 and
Proposition 2.6, arXiv:2602.09110v1, pp. 7-9). For `0 < ε ≤ 1` and a cap `M ≥ 1` with `M ε < 1`,
consider two autobidders and two items with values `(1, ε)` and `(0, 1)` and no reserve prices.
The instance has exactly one autobidding equilibrium: both autobidders sit at the cap,
`m = (M, M)`, each wins the item it values most, and the revenue is `M ε`. -/
theorem sbe_small_cap_unique (ε M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 1 ≤ M) (hMε : M * ε < 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsEquilibrium ![M, M] ![![1, 0], ![0, 1]] ∧
    I.revenue ![M, M] ![![1, 0], ![0, 1]] = M * ε ∧
    ∀ m x, I.IsEquilibrium m x → m = ![M, M] ∧ x = ![![1, 0], ![0, 1]] := by
  sorry

end AutobidInapprox
