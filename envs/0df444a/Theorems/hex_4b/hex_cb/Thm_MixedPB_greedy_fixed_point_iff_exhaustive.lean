-- Prove2me | Theorems.hex_4b.hex_cb.Thm_MixedPB_greedy_fixed_point_iff_exhaustive
-- name    : MixedPB.greedy_fixed_point_iff_exhaustive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:00.327829+00:00
-- url     : https://prove2.me/theorems/4bcb48b5-aafc-591a-8b6e-d7cf06a9c5ef
-- title:
--   Greedy fixes P₀ iff P₀ is exhaustive
-- statement:
--   **Greedy leaves a pre-selected set unchanged exactly when that set is exhaustive.**
--
--   Let $I$ be a participatory budgeting instance, $B_{\mathrm G}$ a Greedy budget and $P_0$ a set of pre-selected projects. Recall that $P_0$ is exhaustive at $B_{\mathrm G}$ if $c(P_0)+c(p)>B_{\mathrm G}$ for every $p\notin P_0$.
--
--   1. $P_0$ is an outcome of the standard rule $\mathrm{Greedy}(B_{\mathrm G},P_0)$ if and only if $P_0$ is exhaustive at $B_{\mathrm G}$.
--   2. If $P_0$ is exhaustive at $B_{\mathrm G}$, then every outcome of either variant of Greedy (standard or with early stopping) started from $P_0$ equals $P_0$.
--
--   Greedy "iteratively selects an affordable project ... until no affordable projects remain" (Section 2), and in a mixed rule it starts from the projects selected by earlier rules (Section 3). The result says that the Greedy stage, for example a final Greedy completion, has no effect precisely when the earlier stages have already produced an exhaustive set. Otherwise standard Greedy must add at least one project. This is the mechanism behind the endpoints of the interpolation $R_M([\alpha_{\mathrm G}B,B,B])$ studied in Section 6.
--
--   **Formalization Note** Outcomes are end points of the run relation `GreedyRun`, which retains arbitrary tie-breaking. The proof uses that runs only ever add projects.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 2 (PDF p. 3, Greedy selects affordable projects until none remain) and Section 3 (PDF pp. 4-6, Greedy(B_G, P0) and Greedy with early stopping)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem greedy_fixed_point_iff_exhaustive {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    (IsGreedyOutcome I .standard B_G P₀ P₀ ↔ ExhaustiveAt I B_G P₀) ∧
    (ExhaustiveAt I B_G P₀ → ∀ v T, IsGreedyOutcome I v B_G P₀ T → T = P₀) := by sorry

end MixedPB
