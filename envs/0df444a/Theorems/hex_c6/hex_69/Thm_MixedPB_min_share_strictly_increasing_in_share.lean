-- Prove2me | Theorems.hex_c6.hex_69.Thm_MixedPB_min_share_strictly_increasing_in_share
-- name    : MixedPB.min_share_strictly_increasing_in_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:58:50.319253+00:00
-- url     : https://prove2.me/theorems/c66978e4-160d-517b-ad64-7c8eec4c1821
-- title:
--   Minimum voter budget share strictly increases with the share
-- statement:
--   For fixed voter payments, the minimum voter budget share strictly increases with the available budget share.
--
--   Let $I$ be a participatory-budgeting instance with total budget $B>0$, and let $(\pi_i)_{i\in N}$ be real voter payments. Let $0\le\alpha<\alpha'$, and suppose:
--
--   - $b$ is the rebalanced budget profile for share $\alpha$ and $b'$ the one for share $\alpha'$ (Definition 7);
--   - $s$ and $s'$ are their minimum voter budget shares (Definition 9).
--
--   Then
--   $$
--   s<s' .
--   $$
--
--   In the budget-increase variant of Appendix D, each budget-increase step raises the MES share from $\alpha^x$ to $\alpha^{x+1}=\alpha^x+\beta/B$ while keeping the payments fixed. This lemma shows that every such step strictly raises the minimum voter budget share $\alpha^{\pay{M}(x)}$, and hence strictly strengthens the EJR+-type guarantee parameterized by it.
--
--   **Formalization Note** Uses `IsRebalanced` and `IsMinimumVoterBudgetShare` (normalized by $B$) from the platform definitions.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Definitions 7 and 9, applied to the budget-increase procedure of Appendix D (alpha^x = alpha + x beta / B); arXiv 2606.23320v2

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem min_share_strictly_increasing_in_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (hα : 0 ≤ α) (hαα' : α < α') (π b b' : Fin n → ℝ)
    (s s' : ℝ)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π b')
    (hs : IsMinimumVoterBudgetShare I π b s) (hs' : IsMinimumVoterBudgetShare I π b' s') :
    s < s' := by sorry

end MixedPB
