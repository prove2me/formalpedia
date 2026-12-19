-- Prove2me | Theorems.hex_66.hex_cd.Thm_AutobidInapprox_irrational_equilibrium
-- name    : AutobidInapprox.irrational_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:42:30.812976+00:00
-- url     : https://prove2.me/theorems/66cd8b96-a18e-5a5e-a3a0-0f9c48db46d8
-- title:
--   Exact autobidding equilibria can be irrational: the unique equilibrium has $m_0=(5+\sqrt5)/2$
-- statement:
--   Footnote 5 of the paper recalls an observation of Filos-Ratsikas et al. (2024): an exact autobidding equilibrium (Definition 2.1) can be supported on irrational numbers. This motivates the relaxation to approximate equilibria (Definition 2.5). This theorem gives an explicit instance with rational data in which **every** exact equilibrium is irrational.
--
--   Consider the plain instance (no reserve prices) with two autobidders, three items, multiplier cap $M=4$, and values
--   $$v=\begin{pmatrix}1&1&0\\0&2&1\end{pmatrix}.$$
--   Every autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ of this instance satisfies
--   $$m_0=\frac{5+\sqrt5}{2},\qquad m_1=\frac{5+\sqrt5}{4},\qquad x_{0,1}=\frac{3-\sqrt5}{2}.$$
--   In particular, $m_0$ is irrational.
--
--   Each autobidder gets one item for free. The shared item $1$ must be split, with the bids tied at $m_0=2m_1$. Both RoS constraints bind, and they read
--   $$x_{0,1}(m_0-1)=1,\qquad (1-x_{0,1})(m_0-2)=1.$$
--   This system forces $m_0^2-5m_0+5=0$. Hence no algorithm that outputs exact rational equilibria can exist in general.
--
--   **Formalization Note** Autobidders and items are indexed from $0$. The instance is written as an anonymous constructor with values, cap, reserve prices and signals, the last two identically $0$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9, footnote 5 (citing Filos-Ratsikas et al. 2024) and Definition 2.1; the concrete instance is ours

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

namespace AutobidInapprox

/-- **Exact autobidding equilibria can be irrational** (arXiv:2602.09110v1, p. 9, footnote 5,
attributed to Filos-Ratsikas et al. 2024). In the plain instance with two autobidders, three items,
rational values `v = ((1,1,0),(0,2,1))` and `M = 4`, every autobidding equilibrium `(m, x)` has
`m₀ = (5+√5)/2`, `m₁ = (5+√5)/4` and `x₀₁ = (3−√5)/2`; in particular `m₀` is irrational. -/
theorem irrational_equilibrium (m : Fin 2 → ℝ) (x : Fin 2 → Fin 3 → ℝ)
    (heq : (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsEquilibrium m x) :
    m 0 = (5 + √5) / 2 ∧ m 1 = (5 + √5) / 4 ∧ x 0 1 = (3 - √5) / 2 ∧ Irrational (m 0) := by
  sorry

end AutobidInapprox
