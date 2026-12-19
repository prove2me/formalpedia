-- Prove2me | Theorems.hex_b6.hex_0c.Thm_ProperEqExtensive_Sec2_properEq_closed
-- name    : ProperEqExtensive.Sec2.properEq_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:26:59.750333+00:00
-- url     : https://prove2.me/theorems/b60c7764-435e-5c43-82bd-4919c8b7ee83
-- title:
--   The set of normal-form proper equilibria is closed
-- statement:
--   Let $G$ be a finite normal-form game. The set of proper equilibria (Definition 2.5) is closed in the space of mixed-strategy profiles: if every $\pi^{(k)}$ is a proper equilibrium and $\pi^{(k)}\to\pi^\ast$, then $\pi^\ast$ is a proper equilibrium,
--
--   $$\pi^{(k)}\in\mathrm{PE}(G)\ \ \forall k,\qquad\pi^{(k)}\to\pi^\ast\quad\Longrightarrow\quad\pi^\ast\in\mathrm{PE}(G).$$
--
--   Proper equilibria are defined as limits of $\varepsilon^{(t)}$-proper equilibria with $\varepsilon^{(t)}\to0$, and by a diagonal argument a limit of such limits is again one. Closedness and compactness of the set of proper equilibria are standard properties that underlie the approximation problems of Section 2.2.2, which ask for points close to this set.
--
--   **Formalization Note** The notion is `NFGame.IsProperEq`, and convergence is in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.5, p. 5 (PDF p. 7); Section 2.2.2.

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEq_closed {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πk : ℕ → ∀ j, S j → ℝ) (πs : ∀ j, S j → ℝ)
    (hk : ∀ k, G.IsProperEq (πk k)) (hlim : Tendsto πk atTop (𝓝 πs)) : G.IsProperEq πs := by sorry

end ProperEqExtensive.Sec2
