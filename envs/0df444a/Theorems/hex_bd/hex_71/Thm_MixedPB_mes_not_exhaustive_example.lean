-- Prove2me | Theorems.hex_bd.hex_71.Thm_MixedPB_mes_not_exhaustive_example
-- name    : MixedPB.mes_not_exhaustive_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:08:30.784029+00:00
-- url     : https://prove2.me/theorems/bd715ab1-8888-50d2-b828-203abb82cfd8
-- title:
--   MES is not exhaustive (example)
-- statement:
--   **The Method of Equal Shares is not exhaustive** (Appendix G.2): after its execution, an affordable project can remain unchosen.
--
--   There is a participatory budgeting instance $I$ with $n=2$ voters and budget $B$ such that $\emptyset$ is the outcome of $\mathrm{MES}(B,\emptyset)$, in which each voter starts with $B/n$ under cost satisfaction, yet $\emptyset$ is not exhaustive at budget $B$.
--
--   Concretely, take $B=2$ and a single project $p$ with $c(p)=3/2$, approved only by voter $1$. Each voter receives $B/n=1$. The only supporter of $p$ holds $1<3/2$, so MES stops immediately with the empty outcome. Yet $c(\emptyset)+c(p)=3/2\le 2=B$, so $p$ is affordable.
--
--   As the paper explains, this happens "because MES is constrained to only select projects that can be funded by their supporters". It is the reason why MES is completed by Greedy and run with budget increase in the mixed rules $R_{M+}$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix G.2 (PDF p. 36): 'MES ... is not exhaustive, i.e., after its execution, there can be unchosen affordable projects'

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem mes_not_exhaustive_example :
    ∃ I : Instance 2 (Fin 1),
      IsCostMESOutcome I ∅ (fun _ => I.budget / 2) ∅ ∧ ¬ ExhaustiveAt I I.budget ∅ := by sorry

end MixedPB
