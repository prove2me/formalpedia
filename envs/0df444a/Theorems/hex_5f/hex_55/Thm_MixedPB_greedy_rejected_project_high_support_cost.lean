-- Prove2me | Theorems.hex_5f.hex_55.Thm_MixedPB_greedy_rejected_project_high_support_cost
-- name    : MixedPB.greedy_rejected_project_high_support_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:26:05.438285+00:00
-- url     : https://prove2.me/theorems/5f55017d-5fa6-543f-9cb6-5b08b1d27279
-- title:
--   Greedy-rejected projects: $c(P_0^\prime)+c(p)>B_G$ for the high-support part $P_0^\prime$
-- statement:
--   **A project rejected by standard Greedy is unaffordable on top of the selected projects with at least as many supporters.**
--
--   Let $P_0$ be the outcome of standard Greedy (any tie-breaking) with budget $B_G$, started from $\emptyset$, and let $p\notin P_0$. Let
--   $$
--   P_0'=\{p'\in P_0 : |N_{p'}|\ge|N_p|\}
--   $$
--   be the selected projects with at least as many supporters as $p$. Then
--   $$
--   c(P_0')+c(p)>B_G .
--   $$
--
--   This is the first step of the proof of Theorem 3 in the source: "Greedy did not select $p$, which means that there exists $P_0'\subseteq P_0$ with $|N_{p'}|\ge|N_p|$ for all $p'\in P_0'$ and $c(P_0')+c(p)>B_1$". As long as $p$ is affordable, every project Greedy selects has at least $|N_p|$ supporters. So when $p$ first becomes unaffordable, all projects selected so far lie in $P_0'$.
--
--   **Formalization Note** The statement is for the standard variant. For Greedy with early stopping it can fail, for example when Greedy stops at an expensive, more popular project while a cheap $p$ would still fit.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix A.2, proof of Theorem 3, first paragraph ("Greedy did not select p, which means that there exists P'_0 ⊆ P_0 with |N_p'| ≥ |N_p| ... and c(P'_0)+c(p) > B_1")

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem greedy_rejected_project_high_support_cost {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P)
    (h : IsGreedyOutcome I .standard B_G ∅ P₀) (p : P) (hp : p ∉ P₀) :
    B_G < costSet I (P₀.filter fun q => (supporters I p).card ≤ (supporters I q).card) +
      I.cost p := by sorry

end MixedPB
