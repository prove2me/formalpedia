-- Prove2me | Theorems.hex_bc.hex_13.Thm_MixedPB_proposition_3_equal_split_mes_style_strict
-- name    : MixedPB.proposition_3_equal_split_mes_style_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:44:24.626051+00:00
-- url     : https://prove2.me/theorems/bc13b1d4-49e3-56f6-868f-113581c5c679
-- title:
--   Proposition 3 is strict: $\alpha^{ES}<\alpha^{MS}$ can occur
-- statement:
--   The last inequality of Proposition 3 can be strict: $\alpha^{\text{Equal-Split}}<\alpha^{\text{MES-Style}}$ occurs, even with positive available budget share and $c(P_0)\le B_{\text{MES}}$.
--
--   Consider $n=2$ voters, instance budget $B=\tfrac72$, and two projects:
--   1. $p_0$ of cost $2$, approved by both voters;
--   2. $p_1$ of cost $1$, approved by voter $1$ only.
--
--   Pre-select $P_0=\{p_0,p_1\}$ and give MES the whole budget, $B_{\text{MES}}=\tfrac72$. Then $c(P_0)=3$ and the available budget share is $\alpha=\tfrac{1/2}{7/2}=\tfrac17>0$.
--
--   The two pre-allocation methods produce:
--   - Equal-Split: voter $1$ pays $\tfrac22+1=2$ and voter $2$ pays $1$, so $\pi=(2,1)$.
--   - MES-Style: start from $\tfrac74$ per voter and process $p_1$, then $p_0$. Voter $1$ pays $1$ for $p_1$, leaving $\tfrac34$. For $p_0$, voter $1$ is capped at $\tfrac34$ and voter $2$ pays $\tfrac54$, so $\pi=(\tfrac74,\tfrac54)$.
--
--   Rebalancing the remaining $\alpha B=\tfrac12$ equalizes the MES-Style endowments at $\tfrac74$. For Equal-Split the level only reaches $\tfrac32$, all of the $\tfrac12$ going to voter $2$. The minimum voter budget shares are therefore
--   $$
--   \alpha^{\text{Equal-Split}}=\frac{(3/2)\cdot 2}{7/2}=\frac67\ <\ 1=\frac{(7/4)\cdot2}{7/2}=\alpha^{\text{MES-Style}}.
--   $$
--
--   MES-Style already spreads the cost of shared projects toward voters who have paid less, so less rebalancing is needed. Combined with the strict Null $<$ Value-Based $<$ Equal-Split example, every inequality of Proposition 3 can be strict.
--
--   **Formalization Note** The MES-Style payment is witnessed by an explicit `MESStyleRun` (processing order $p_1,p_0$). Both profiles are `IsPreallocationProfile`, and the shares are `IsMinimumVoterBudgetShare`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 3 (alpha^ES <= alpha^MS), Methods 2-3 (MES-Style and Equal-Split pre-allocation), Definitions 7 and 9; strictness of the last inequality.

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem proposition_3_equal_split_mes_style_strict :
    ∃ (I : Instance 2 (Fin 2)) (P₀ : Finset (Fin 2)) (B_MES α : ℝ)
      (πE πM bE bM : Fin 2 → ℝ) (sE sM : ℝ),
      AvailableShare I B_MES P₀ α ∧ 0 < α ∧ costSet I P₀ ≤ B_MES ∧
      IsEqualSplitPayment I P₀ πE ∧ IsMESStylePayment I B_MES P₀ πM ∧
      IsPreallocationProfile I P₀ α πE bE ∧ IsPreallocationProfile I P₀ α πM bM ∧
      IsMinimumVoterBudgetShare I πE bE sE ∧ IsMinimumVoterBudgetShare I πM bM sM ∧
      sE < sM := by sorry

end MixedPB
