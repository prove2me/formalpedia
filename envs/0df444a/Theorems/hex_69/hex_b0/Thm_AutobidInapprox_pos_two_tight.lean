-- Prove2me | Theorems.hex_69.hex_b0.Thm_AutobidInapprox_pos_two_tight
-- name    : AutobidInapprox.pos_two_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:30.463283+00:00
-- url     : https://prove2.me/theorems/69b01f3c-56ac-5f8d-b770-c8217ed7d045
-- title:
--   Price of stability $2$: every equilibrium of the $2\times2$ example has welfare $1+\varepsilon$
-- statement:
--   The factor $2$ of Proposition 2.6 is tight not only for the worst equilibrium (price of anarchy) but also for the best one (price of stability).
--
--   Let $0<\varepsilon\le1$. Consider the plain instance with two autobidders and two items, values
--   $$v=\begin{pmatrix}1&\varepsilon\\0&1\end{pmatrix},\qquad M=\frac2\varepsilon .$$
--   Every autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ of this instance has welfare
--   $$\mathrm{LWel}(\boldsymbol x)=1+\varepsilon,$$
--   whereas giving each item to its highest-value autobidder yields welfare $2$ (see `poa_two_tight`).
--
--   The reason is that autobidder $0$ wins item $1$ for free, so its RoS constraint is slack unless it also buys item $2$, and maximal pacing pushes its multiplier up. If autobidder $1$ won any part of item $2$, its RoS constraint would force $m_0\varepsilon\le1$, hence $m_0<M$. Autobidder $0$'s RoS constraint would then have to bind, which is impossible at the resulting prices. So autobidder $0$ wins both items.
--
--   Consequently even the welfare-optimal equilibrium attains only a $\frac{1+\varepsilon}{2}$ fraction of the optimal welfare. This is why the paper's objective (3), which approximates the best equilibrium, differs from the price-of-anarchy benchmark $\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)$ by up to a factor $2$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 5 (interaction of Table 5 as 'the simplest example establishing the tightness of the PoA of 2'), Proposition 2.6 (p. 9) and objective (3) (p. 9)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

namespace AutobidInapprox

/-- **Even the best equilibrium can lose a factor 2** (arXiv:2602.09110v1, p. 5 and Proposition 2.6:
the edge/incumbent interaction "is the simplest example establishing the tightness of the PoA of 2").
On the instance of `poa_two_tight` (values `(1, ε)` and `(0, 1)`, `M = 2/ε`, `0 < ε ≤ 1`), every
autobidding equilibrium has welfare exactly `1 + ε`, while the optimal allocation has welfare `2`;
so the price of stability is `2/(1 + ε)`, not just the price of anarchy. -/
theorem pos_two_tight (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ)
    (heq : (⟨![![1, ε], ![0, 1]], 2 / ε, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 2)).IsEquilibrium m x) :
    (⟨![![1, ε], ![0, 1]], 2 / ε, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 2)).welfare x = 1 + ε := by sorry

end AutobidInapprox
