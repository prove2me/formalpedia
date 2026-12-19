-- Prove2me | Theorems.hex_7d.hex_de.Thm_ProperEqExtensive_Sec2_perfectEq_closed
-- name    : ProperEqExtensive.Sec2.perfectEq_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:29:22.034614+00:00
-- url     : https://prove2.me/theorems/7ddeac11-dca3-5042-83f4-1a8a8ace390a
-- title:
--   The set of normal-form perfect equilibria is closed
-- statement:
--   Let $G$ be a finite normal-form game. The set of (trembling-hand) perfect equilibria (Definition 2.5) is closed: if every $\pi^{(k)}$ is a perfect equilibrium and $\pi^{(k)}\to\pi^\ast$, then $\pi^\ast$ is a perfect equilibrium,
--
--   $$\pi^{(k)}\in\mathrm{PerfEq}(G)\ \ \forall k,\qquad\pi^{(k)}\to\pi^\ast\quad\Longrightarrow\quad\pi^\ast\in\mathrm{PerfEq}(G).$$
--
--   Perfect equilibria are limits of $\varepsilon^{(t)}$-perfect equilibria (Definition 2.3: fully mixed, with every strictly suboptimal pure strategy played with probability at most $\varepsilon$), and by a diagonal argument limits of such limits are again of this form. This is the companion to the closedness of the set of proper equilibria.
--
--   **Formalization Note** The notion is `NFGame.IsPerfectEq`, and convergence is in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definitions 2.3 and 2.5, p. 5 (PDF p. 7).

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_closed {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsPerfectEq (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsPerfectEq πs := by sorry

end ProperEqExtensive.Sec2
