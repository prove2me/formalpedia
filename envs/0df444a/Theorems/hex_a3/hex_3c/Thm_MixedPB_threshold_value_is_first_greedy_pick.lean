-- Prove2me | Theorems.hex_a3.hex_3c.Thm_MixedPB_threshold_value_is_first_greedy_pick
-- name    : MixedPB.threshold_value_is_first_greedy_pick
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:44:42.336381+00:00
-- url     : https://prove2.me/theorems/a33cf92b-c795-5f94-ba8d-9d07c76f7ff3
-- title:
--   Distinct values: $v^*$ is the value of Greedy's first pick outside $P_0$
-- statement:
--   **With distinct values, the threshold value is the value of Greedy's first pick outside $P_0$.**
--
--   Let $I$ be a participatory-budgeting instance with cost satisfaction, so the value of a project is $v(p)=|N_p|$. Assume that all projects have distinct values. Let $P_0$ be the pre-selected projects with $c(P_0)\le B_{\mathrm{MES}}$. Run standard Greedy with budget $B_{\mathrm{MES}}$ from the empty set, which repeatedly adds an affordable project of maximum support. Suppose that after some steps it has selected a set $S\subseteq P_0$, and that its next pick is a project $x\notin P_0$; that is, $x$ is the first project outside $P_0$ selected by $\mathrm{Greedy}(B_{\mathrm{MES}},\emptyset)$. Then $v(x)$ is the threshold value:
--
--   $$
--   v^*=\max_{p\in P\setminus P_0}\{v(p)\mid c(U(p))+c(p)\le B_{\mathrm{MES}}\}=v(x),
--   $$
--
--   where $U(p)=\{p'\in P_0: v(p')\ge v(p)\}$ is the upper contour set of $p$ in $P_0$.
--
--   This is the remark after the definition of the Value-Based method in Section 3: "In the case that all projects have distinct values, the threshold value $v^*$ is the value of the first project from $P\setminus P_0$ that $\mathrm{Greedy}(B_{\mathrm{MES}},\emptyset)$ would select."
--
--   **Formalization Note** The partial Greedy run from $\emptyset$ to $S$ is expressed as the reflexive-transitive closure of single standard-Greedy steps (`Relation.ReflTransGen`), and "the next pick is $x$" as `MaxSupportAffordable I B_MES S x`. The hypothesis $c(P_0)\le B_{\mathrm{MES}}$ holds in the mixed-rule setting, where $B_{\mathrm{MES}}=c(P_0)+\alpha B$ with $\alpha\ge0$; the remark can fail without it.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 3, Method 4 (Value-Based), PDF p. 8: "In the case that all projects have distinct values, the threshold value v* is the value of the first project from P \ P0 that Greedy(B_MES, emptyset) would select."

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

theorem threshold_value_is_first_greedy_pick {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P) (hP₀ : costSet I P₀ ≤ B_MES)
    (hdist : ∀ p q, projectValue I I.cost p = projectValue I I.cost q → p = q)
    (S : Finset P)
    (hrun : Relation.ReflTransGen
      (fun A A' => ∃ p, MaxSupportAffordable I B_MES A p ∧ A' = insert p A) ∅ S)
    (hS : S ⊆ P₀) (x : P) (hx : x ∉ P₀) (hxS : MaxSupportAffordable I B_MES S x) :
    IsThresholdValue I I.cost B_MES P₀ (projectValue I I.cost x) := by sorry

end MixedPB
