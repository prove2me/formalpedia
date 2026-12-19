-- Prove2me | Theorems.hex_8e.hex_f5.Thm_MixedPB_multiwinner_ejr_plus_implies_classical_ejr
-- name    : MixedPB.multiwinner_ejr_plus_implies_classical_ejr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:47.516637+00:00
-- url     : https://prove2.me/theorems/8ef5756f-48d4-5680-8729-555495efb00c
-- title:
--   Multiwinner EJR+ implies classical EJR; MES satisfies EJR
-- statement:
--   In multiwinner instances, EJR+ (Definition 10) implies the classical extended justified representation (EJR) of Aziz et al. In particular, MES satisfies classical EJR.
--
--   Let $I$ be a multiwinner instance: all project costs are $1$ and the budget $B$ is an integer (the committee size). A voter group $N'\subseteq N$ is **$\ell$-cohesive**, for an integer $\ell\ge1$, if
--
--   $$
--   |N'|\ge \ell\cdot\frac nB \qquad\text{and}\qquad \Bigl|\bigcap_{i\in N'}A_i\Bigr|\ge\ell .
--   $$
--
--   1. If an outcome $W$ satisfies EJR+ (with $\alpha=1$), then every $\ell$-cohesive group $N'$ contains a voter $i$ with $|A_i\cap W|\ge\ell$.
--   2. Consequently, every outcome $W$ of MES with per-voter budgets $B/n$ and no pre-selected projects has this property ([MES satisfies EJR+ in multiwinner instances](p2m:theorem/ccc0516a-3648-5640-bac3-7e5c47c3d8cb)).
--
--   This connects the paper's multiwinner discussion (Section 7.1), stated in terms of EJR+, with the classical EJR axiom for committee elections.
--
--   **Formalization Note** The size condition is $\ell n\le|N'|\,B$, and $|A_i\cap W|$ is the voter's cost satisfaction under unit costs.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.1 (Multiwinner Voting, Definition 10 EJR+); classical EJR from Aziz, Brill, Conitzer, Elkind, Freeman, Walsh 2017 (Justified Representation in Approval-Based Committee Voting)

import Theorems.hex_cc.hex_c0.Thm_MixedPB_multiwinner_mes_satisfies_ejr_plus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem multiwinner_ejr_plus_implies_classical_ejr {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) :
    (∀ W : Finset P, MultiwinnerEJRPlus I 1 W →
      ∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) ∧
    (∀ W : Finset P, IsCostMESOutcome I ∅ (fun _ => I.budget / n) W →
      ∀ (N' : Finset (Fin n)) (ℓ : ℕ), 1 ≤ ℓ → (ℓ : ℝ) * n ≤ N'.card * I.budget →
        ℓ ≤ (commonApproved I N').card → ∃ i ∈ N', ℓ ≤ (I.approvals i ∩ W).card) := by sorry

end MixedPB
