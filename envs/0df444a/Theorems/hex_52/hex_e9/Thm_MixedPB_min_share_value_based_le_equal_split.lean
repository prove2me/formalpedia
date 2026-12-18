-- Prove2me | Theorems.hex_52.hex_e9.Thm_MixedPB_min_share_value_based_le_equal_split
-- name    : MixedPB.min_share_value_based_le_equal_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:15:25.431328+00:00
-- url     : https://prove2.me/theorems/52e923aa-3fe2-5dcc-a471-705fa2fbf699
-- title:
--   Proposition 3: alpha(Value-Based) <= alpha(Equal-Split)
-- statement:
--   **Value-Based pre-allocation leaves a weakly smaller minimum voter budget share than Equal-Split.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$, total budget $B>0$, project costs $c(p)>0$ and supporter sets $N_p\neq\emptyset$. Also fix pre-selected projects $P_0$, an available MES share $\alpha$, and positive satisfaction values $\mu(p)>0$.
--
--   - Under **Equal-Split**, voter $i$ pays $\pi'_i=\sum_{p\in P_0\cap A_i} c(p)/|N_p|$.
--   - Under **Value-Based**, with project value $v(p)=|N_p|\,\mu(p)/c(p)$ and threshold value $v^*$, voter $i$ pays
--   $$\pi_i=\sum_{p\in P_0\cap A_i}\frac{\mu(p)}{\max\{v(p),v^*\}}.$$
--
--   Let $b$ and $b'$ be rebalanced MES budget profiles (Definition 7) for $\pi$ and $\pi'$ respectively, with the same share $\alpha$. Let $\alpha_{\text{Value-Based}}$ and $\alpha_{\text{Equal-Split}}$ be the resulting minimum voter budget shares (Definition 9). Then
--
--   $$
--   \alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}} .
--   $$
--
--   This is the second inequality in Proposition 3, $\alpha=\alpha_{\text{Null}}\le\alpha_{\text{Value-Based}}\le\alpha_{\text{Equal-Split}}\le\alpha_{\text{MES-Style}}$. It holds because voters pay weakly less for each project they support under Value-Based than under Equal-Split.
--
--   **Formalization Note** Uses `IsValueBasedPayment`, `IsEqualSplitPayment`, `IsRebalanced`, and `IsMinimumVoterBudgetShare` from the platform definitions. The threshold value $v^*$ is arbitrary in the proof (only positivity of $\mu$ is used).
-- source:
--   arXiv:2606.23320v2, Appendix A, proof of Proposition 3 (second bullet: alpha_Value-Based <= alpha_Equal-Split); Definitions 7 and 9, Section 3 Value-Based and Equal-Split methods

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Proposition 3, second claim: the minimum voter budget share of the Value-Based method is at
most that of the Equal-Split method. -/
theorem min_share_value_based_le_equal_split {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (B_MES α : ℝ) (P₀ : Finset P)
    (π π' b b' : Fin n → ℝ) (vstar : ℝ)
    (hVB : IsValueBasedPayment I μ B_MES P₀ π vstar) (hES : IsEqualSplitPayment I P₀ π')
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α π' b') (αVB αES : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αVB) (h' : IsMinimumVoterBudgetShare I π' b' αES) :
    αVB ≤ αES := by sorry

end MixedPB
