-- Prove2me | Theorems.hex_94.hex_32.Thm_ProperEqExtensive_Sec2_efpe_qpe_incomparable
-- name    : ProperEqExtensive.Sec2.efpe_qpe_incomparable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:00:32.490866+00:00
-- url     : https://prove2.me/theorems/9432b0f8-11c2-5cce-a789-aa51ba4a5cb6
-- title:
--   Extensive-form perfect and quasi-perfect equilibria are incomparable
-- statement:
--   Extensive-form perfect equilibria (EFPEs) and quasi-perfect equilibria (QPEs) are incomparable: neither refinement contains the other.
--
--   Both notions are defined for an extensive-form game in sequence form, as limits of fully mixed profiles $x^{(t)}$ with trembles $\varepsilon_t\downarrow 0$. They differ in how a player evaluates an action $a$ at its decision point $j$:
--
--   1. **EFPE** (agent-form trembles, Selten). The value of $a$ is its realized continuation value under the player's own fully mixed play, $\mathrm{subVal}(a)=\frac{1}{x[a]}\sum_{\tau\succeq a}u[\tau]\,x[\tau]$. An action whose value is strictly below that of another action at $j$ gets behavioral probability at most $\varepsilon_t$.
--   2. **QPE** (van Damme). The value of $a$ is its best continuation value $u^*(a)=\max\{\langle u,y\rangle : y\in X,\ y[a]=1\}$, which ignores the player's own future trembles. An action whose best continuation value is strictly below that of another action at $j$ gets behavioral probability at most $\varepsilon_t$.
--
--   **Claim.** There are extensive-form games $\Gamma_1,\Gamma_2$ and profiles $x_1,x_2$ such that
--
--   $$
--   x_1\in\mathrm{EFPE}(\Gamma_1)\setminus\mathrm{QPE}(\Gamma_1)\qquad\text{and}\qquad x_2\in\mathrm{QPE}(\Gamma_2)\setminus\mathrm{EFPE}(\Gamma_2).
--   $$
--
--   The source states this incomparability in its discussion of related work, citing Mertens (1995), and draws both notions as incomparable refinements in Figure 3 of Appendix B. It complements the facts that normal-form proper equilibria are quasi-perfect and that both EFPEs and QPEs are Nash equilibria.
--
--   **Formalization Note** `EFG.IsExtPerfectEq` is the agent-form trembling-hand definition from `Def_ProperEqExtensive_EFPE`, and `EFG.IsQuasiPerfectEq` is the sequence-form quasi-perfect definition from `Def_ProperEqExtensive_QPE`. Both are limits of $\varepsilon_t$-equilibria with $\varepsilon_t>0$ and $\varepsilon_t\to0$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (Related work), PDF p. 6: 'extensive-form perfect equilibria (EFPEs) and quasi-perfect equilibria (QPEs) [van Damme, 1991], which are incomparable [Mertens, 1995]'; Appendix B, Figure 3, PDF p. 22.

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem efpe_qpe_incomparable :
    (∃ (Γ : EFG) (x : Γ.Profile), Γ.IsExtPerfectEq x ∧ ¬ Γ.IsQuasiPerfectEq x) ∧
      (∃ (Γ : EFG) (x : Γ.Profile), Γ.IsQuasiPerfectEq x ∧ ¬ Γ.IsExtPerfectEq x) := by sorry

end ProperEqExtensive.Sec2
