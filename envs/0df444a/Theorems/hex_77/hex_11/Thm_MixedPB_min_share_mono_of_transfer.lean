-- Prove2me | Theorems.hex_77.hex_11.Thm_MixedPB_min_share_mono_of_transfer
-- name    : MixedPB.min_share_mono_of_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:52:59.607961+00:00
-- url     : https://prove2.me/theorems/7711201b-6229-546d-ba16-49f5924aee60
-- title:
--   Lower payments with matching budget increase raise the minimum share
-- statement:
--   **Lower payments plus a matching budget increase do not lower the minimum voter budget share.**
--
--   Fix a PB instance with voters $N=\{1,\dots,n\}$ and budget $B>0$. Consider two pre-allocation outcomes.
--
--   - Stage-1 payments $\pi$ with available MES share $\alpha$, rebalanced budgets $b$ (Definition 7), and minimum voter budget share $\alpha_v=n\min_i(\pi_i+b_i)/B$ (Definition 9).
--   - Stage-1 payments $\pi'$ with available MES share $\alpha'$, rebalanced budgets $b'$, and minimum voter budget share $\alpha'_v$.
--
--   Suppose every voter pays weakly less in the second outcome, and the available budget grows by at least the total reduction in payments:
--
--   $$
--   \pi'_i\le\pi_i\ \ (i\in N),\qquad \sum_{i\in N}\pi_i-\sum_{i\in N}\pi'_i\ \le\ \alpha'B-\alpha B .
--   $$
--
--   Then
--
--   $$
--   \alpha_v\le\alpha'_v .
--   $$
--
--   This is claim (1) in Case 2 of the proof of Theorem 2. There, $P_0'\subseteq P_0$, the payments $\pi'$ are the Value-Based payments for $P_0'$, and $\alpha'B=B_{\text{MES}}-c(P_0')$. Since every project of $P_0'$ is fully funded, $\sum\pi-\sum\pi'\le c(P_0)-c(P_0')=\alpha'B-\alpha B$.
--
--   **Formalization Note** Uses `IsRebalanced` and `IsMinimumVoterBudgetShare` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Section 4, proof of Theorem 2, Case 2, claim (1) (alpha'_v >= alpha_v); Definitions 7 and 9

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

namespace MixedPB

/-- Claim (1) in Case 2 of the proof of Theorem 2, in general form: if every voter's stage-1
payment weakly decreases (`π' ≤ π`) and the available MES budget grows by at least the total
decrease (`∑ π - ∑ π' ≤ α' B - α B`), then the minimum voter budget share weakly increases. -/
theorem min_share_mono_of_transfer {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α α' : ℝ) (π π' b b' : Fin n → ℝ)
    (hπ : ∀ i, π' i ≤ π i)
    (hsum : ∑ i, π i - ∑ i, π' i ≤ α' * I.budget - α * I.budget)
    (hb : IsRebalanced I α π b) (hb' : IsRebalanced I α' π' b') (αv αv' : ℝ)
    (h : IsMinimumVoterBudgetShare I π b αv) (h' : IsMinimumVoterBudgetShare I π' b' αv') :
    αv ≤ αv' := by sorry

end MixedPB
