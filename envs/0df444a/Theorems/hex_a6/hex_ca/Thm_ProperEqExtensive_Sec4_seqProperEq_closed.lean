-- Prove2me | Theorems.hex_a6.hex_ca.Thm_ProperEqExtensive_Sec4_seqProperEq_closed
-- name    : ProperEqExtensive.Sec4.seqProperEq_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:23:19.67224+00:00
-- url     : https://prove2.me/theorems/a6cac93b-b9b0-5341-9fac-2f418885a219
-- title:
--   The set of sequentially proper equilibria is closed
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form. The set of sequentially proper equilibria (Section 4) is closed: if every $x^{(k)}$ is a sequentially proper equilibrium and $x^{(k)}\to x$, then $x$ is a sequentially proper equilibrium. In symbols,
--
--   $$x^{(k)}\in\mathrm{SPE}(\Gamma)\ \ \forall k,\qquad x^{(k)}\to x\quad\Longrightarrow\quad x\in\mathrm{SPE}(\Gamma).$$
--
--   A sequentially proper equilibrium is defined as a limit of $\varepsilon^{(t)}$-sequentially proper equilibria with $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Closedness says that a limit of such limits is again of this form, by a diagonal argument. It shows that the solution set is a closed (indeed compact) subset of the strategy space, the natural target set for the $\delta$-near approximation problems of Section 2.2.2.
--
--   **Formalization Note** The notion is `EFG.IsSeqProperEq`, and convergence is in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): sequentially proper equilibria as limit points; Section 2.2.2 (delta-near solutions).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_closed (Γ : EFG) (xk : ℕ → Γ.Profile) (x : Γ.Profile)
    (hk : ∀ k, Γ.IsSeqProperEq (xk k)) (hlim : Tendsto xk atTop (𝓝 x)) : Γ.IsSeqProperEq x := by sorry

end ProperEqExtensive.Sec4
