-- Prove2me | Theorems.hex_aa.hex_51.Thm_MixedPB_value_based_payments_invariant_under_scaling_satisfaction
-- name    : MixedPB.value_based_payments_invariant_under_scaling_satisfaction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:39:26.094665+00:00
-- url     : https://prove2.me/theorems/aa51ae55-70bf-507e-a2cd-9ec6397e2430
-- title:
--   Value-Based pre-allocation is invariant under rescaling the satisfaction function
-- statement:
--   Let $I$ be a participatory budgeting instance with pre-selected set $P_0$ and MES budget $B_{MES}$, let $\mu$ be a satisfaction function (Section 7.2), and let $t>0$. Write $v_\mu(p)=|N_p|\mu(p)/c(p)$ for the value for money. Recall the Value-Based pre-allocation (Section 4, generalized in Section 7.2):
--
--   - the threshold value $v^*$ is the largest value $v_\mu(p)$ of an eligible project $p\notin P_0$, i.e. one with $c(\{q\in P_0: v_\mu(q)\ge v_\mu(p)\})+c(p)\le B_{MES}$, and $v^*=0$ if there is none;
--   - voter $i$ pays
--   $$
--   \pi_i=\sum_{p\in A_i\cap P_0}\frac{\mu(p)}{\max\{v_\mu(p),v^*\}} .
--   $$
--
--   Replacing $\mu$ by $t\mu$ changes nothing essential:
--
--   1. $t v$ is a threshold value for $t\mu$ if and only if $v$ is a threshold value for $\mu$;
--   2. the payments agree: $\pi^{t\mu}_i$ computed with threshold $t v$ equals $\pi^{\mu}_i$ computed with threshold $v$, for every voter $i$;
--   3. consequently $(\pi, t v)$ is a Value-Based payment profile for $t\mu$ if and only if $(\pi, v)$ is one for $\mu$.
--
--   So the Value-Based pre-allocation, and hence the initial MES budgets it induces, does not depend on the unit in which satisfaction is measured. Together with the scale invariance of MES and of Strong EJR+ up to any project, this shows that the whole mixed rule and its guarantee (Theorem 5) are unit-free.
--
--   **Formalization Note** The scaled satisfaction function is `fun q => t * μ q`; the threshold is `IsThresholdValue`, the payments are `valueBasedPayment`, and the profile predicate is `IsValueBasedPayment`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 4 (Value-Based pre-allocation method, threshold value v*) and Section 7.2 (generalized payments pi_i = sum mu_i(p)/max{v(p), v*}).

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

namespace MixedPB

theorem value_based_payments_invariant_under_scaling_satisfaction {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (t : ℝ) (ht : 0 < t) (B_MES : ℝ) (P₀ : Finset P) :
    (∀ v, IsThresholdValue I (fun q => t * μ q) B_MES P₀ (t * v) ↔
      IsThresholdValue I μ B_MES P₀ v) ∧
    (∀ v, valueBasedPayment I (fun q => t * μ q) P₀ (t * v) = valueBasedPayment I μ P₀ v) ∧
    (∀ (π : Fin n → ℝ) v, IsValueBasedPayment I (fun q => t * μ q) B_MES P₀ π (t * v) ↔
      IsValueBasedPayment I μ B_MES P₀ π v) := by sorry

end MixedPB
