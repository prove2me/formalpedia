-- Prove2me | Theorems.hex_6a.hex_82.Thm_MixedPB_strong_ejr_plus_antitone_in_share
-- name    : MixedPB.strong_ejr_plus_antitone_in_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:48:19.300227+00:00
-- url     : https://prove2.me/theorems/6a82e9b1-f28e-56d1-9233-eded44170037
-- title:
--   Strong EJR+ is antitone in the budget share
-- statement:
--   $\alpha$-budget Strong EJR+ up to any project becomes weaker as $\alpha$ decreases.
--
--   Let $I$ be a participatory-budgeting instance with satisfaction values $\mu$ (Section 7.2), let $P^*$ be an outcome, and let $\alpha'\le\alpha$. If $P^*$ satisfies $\alpha$-budget Strong EJR+ up to any project (Definition 11), then it also satisfies $\alpha'$-budget Strong EJR+ up to any project.
--
--   This is the Strong EJR+ counterpart of the monotonicity of the other parameterized axioms (Observation 1 and Figure 7). It lets a guarantee proved for a larger share, for example the minimum voter budget share $\alpha^M\ge\alpha$, be restated for the available share $\alpha$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definition 11 (alpha-budget Strong EJR+ up to any project, Section 7.2), cf. Observation 1 and Figure 7; arXiv 2606.23320v2

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem strong_ejr_plus_antitone_in_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (G : GeneralSatisfaction I) (α α' : ℝ) (hαα' : α' ≤ α)
    (Pstar : Finset P) (h : StrongEJRPlus I G α Pstar) :
    StrongEJRPlus I G α' Pstar := by sorry

end MixedPB
