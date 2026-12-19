-- Prove2me | Theorems.hex_49.hex_fb.Thm_ProperEqExtensive_AppB_efpe_exists
-- name    : ProperEqExtensive.AppB.efpe_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:20:20.08874+00:00
-- url     : https://prove2.me/theorems/49fbceee-9fa5-57e3-9107-bfe87471dcab
-- title:
--   Extensive-form perfect equilibria exist (Appendix B)
-- statement:
--   Every finite extensive-form game with perfect recall has an extensive-form perfect equilibrium (Selten 1975). This is the existence claim of Appendix B for the extensive-form perfect equilibria of Figure 3: "All notions appearing in Figure 3 are guaranteed to exist."
--
--   Let $\Gamma$ be an $n$-player game in sequence form, with sequence-form polytopes $\mathcal X_1,\dots,\mathcal X_n$ and utility vectors $u_i(x_{-i})$. Then there is a profile $x$ and sequences $x(t)\to x$, $\varepsilon(t)\downarrow 0$ with $\varepsilon(t)>0$, such that every $x(t)$ is an $\varepsilon(t)$-extensive-form perfect equilibrium. That is, for every player $i$, every decision point $j$ of player $i$ and all actions $a,a'\in A_j$, the profile $x(t)$ is fully mixed and
--
--   $$
--   W_{x_i(t)}(ja) < W_{x_i(t)}(ja') \;\Longrightarrow\; x_i(t)[ja]\le \varepsilon(t)\, x_i(t)[p_j].
--   $$
--
--   Here $W_{x_i}(\sigma)$ is the conditional expected utility of the subtree below $\sigma$ against $u_i(x_{-i})$. The existence of NF-proper, quasi-proper and quasi-perfect equilibria follows from that of normal-form proper equilibria. Extensive-form perfect equilibria need a separate argument, because an NF-proper equilibrium need not be perfect in the agent normal form.
--
--   **Formalization Note** Uses the definitions `EFG.IsExtPerfectEq` and `TFDP.subVal` of `Def_ProperEqExtensive_EFPE`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Appendix B, p. 20 (PDF p. 22): 'All notions appearing in Figure 3 are guaranteed to exist', for 'Extensive-form perfect equilibria'. Original: Selten 1975, Int. J. Game Theory 4:25-55, Theorem 5.

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

namespace ProperEqExtensive.AppB

open ProperEqExtensive

theorem efpe_exists (Γ : EFG) : ∃ x : Γ.Profile, Γ.IsExtPerfectEq x := by sorry

end ProperEqExtensive.AppB
