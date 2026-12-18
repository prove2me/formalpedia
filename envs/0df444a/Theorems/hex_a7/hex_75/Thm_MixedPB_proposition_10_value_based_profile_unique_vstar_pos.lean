-- Prove2me | Theorems.hex_a7.hex_75.Thm_MixedPB_proposition_10_value_based_profile_unique_vstar_pos
-- name    : MixedPB.proposition_10_value_based_profile_unique_vstar_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:26:45.65+00:00
-- url     : https://prove2.me/theorems/a775f696-f635-5fc1-a2a8-9ae28720ccdd
-- title:
--   Proposition 10 with $v^* \ge 1$ — uniqueness of the Value-Based budget profile
-- statement:
--   This is Proposition 10 (optimality of the Value-Based pre-allocation method) with the additional hypothesis $v^*\ge 1$.
--
--   Fix $n$ voters $N=\{1,\dots,n\}$, a pre-selected project $p$ with cost $c(p)>0$ and nonempty supporter set $N_p$, an instance budget $B>0$, an MES budget $B_{\mathrm{MES}}\ge c(p)$, and a threshold value $v^*$ with
--   $$1\le v^*\le n-|N_p|.$$
--   Let $\mathcal I$ be the (nonempty) class of all instances, over any finite project set $P\supsetneq\{p\}$, that have budget $B$, cost $c(p)$, supporter set $N_p$, and threshold value $v^*$ under $B_{\mathrm{MES}}$ (with cost satisfaction, so a project's value is its number of supporters). The Value-Based payments are
--   $$\pi^V_i=\begin{cases} c(p)/\max\{|N_p|,v^*\} & i\in N_p,\\ 0 & i\notin N_p,\end{cases}$$
--   and $b^V$ is the rebalanced voter-budget profile of total $B_{\mathrm{MES}}-c(p)$ that maximizes the minimum endowment $\min_i(\pi^V_i+b^V_i)$; let $\alpha_v$ be the resulting minimum voter budget share.
--
--   Let $\mathcal M$ be a pre-allocation method that uses only the fixed data, i.e. produces the same payment profile $\pi^M$ and rebalanced voter-budget profile $b^M$ (of total $B_{\mathrm{MES}}-c(p)$) on every instance of $\mathcal I$. If, on every instance of $\mathcal I$, every terminal run of MES with cost satisfaction started from $\{p\}$ with budgets $b^M$ satisfies $\alpha_v$-budget Strong EJR+ up to any project, then
--   $$b^M=b^V.$$
--
--   The hypothesis $v^*\ge 1$ cannot be dropped: for $v^*=0$ the class $\mathcal I$ contains only instances in which every other project is too expensive to be threshold-eligible, and there the conclusion fails (see `MixedPB.proposition_10_value_based_profile_unique_mod`, which is disproved by an explicit two-voter example). The argument of the source goes through for $v^*\ge1$, with one change in its Case 2: the deviating voter group is taken to be the voters of $N_p$ whose budget falls short of $b^V$, completed by suitably chosen voters outside $N_p$, which also covers $|N_p|=1$.
--
--   **Formalization Note** The statement is that of `MixedPB.proposition_10_value_based_profile_unique_mod` (data structure in `Definitions.Def_MixedPB_Prop10Data`) with the single added hypothesis `hv1 : 1 ≤ vstar`. The class is a `Set` of `FixedDataMember`s characterized by `IsFixedDataMember`; method profiles are single vectors, and MES runs quantify over all tie-breakings.
-- source:
--   arXiv:2606.23320v2, Proposition 10 and its proof, PDFs 33-35; corrected by adding the hypothesis v* >= 1

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_82.hex_48.Def_MixedPB_Prop10Data

set_option autoImplicit false

noncomputable section

universe u
namespace MixedPB

/-- Proposition 10, PDFs 33–35, under the fixed-data/constant-profile reading, with the
extra hypothesis `1 ≤ v*` (the statement fails at `v* = 0`).  Every project carrier in the
class is allowed, every MES tie-breaking is quantified, and the conclusion is equality with
the Value-Based voter-budget profile. -/
theorem proposition_10_value_based_profile_unique_vstar_pos
    (n : ℕ) (hn : 0 < n) (N_p : Finset (Fin n)) (hNp : N_p.Nonempty)
    (B pCost B_MES vstar : ℝ)
    (hB : 0 < B) (hc : 0 < pCost) (hmes : pCost ≤ B_MES)
    (hv0 : 0 ≤ vstar) (hv : vstar ≤ n - N_p.card) (hv1 : 1 ≤ vstar)
    (C : Set (FixedDataMember n))
    (hclass : ∀ J, J ∈ C ↔ IsFixedDataMember N_p B pCost B_MES vstar J)
    (hCne : C.Nonempty)
    (bV bM πM : Fin n → ℝ) (αv : ℝ)
    (hV : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B)
        (fixedValuePayment N_p pCost vstar) bV ∧
      IsMinimumVoterBudgetShare J.I (fixedValuePayment N_p pCost vstar) bV αv)
    (hmethod : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      IsPreallocationProfile J.I {J.p} ((B_MES - pCost) / B) πM bM)
    (hguarantee : ∀ J ∈ C,
      letI := J.fintypeP
      letI := J.decEqP
      ∀ Pstar, IsCostMESOutcome J.I {J.p} bM Pstar →
        StrongEJRPlus J.I (costGeneral J.I) αv Pstar) :
    bM = bV := by sorry

end MixedPB
