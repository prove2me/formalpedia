-- Prove2me | Theorems.hex_4e.hex_9a.Thm_StudentTeacher976_Adaptivity_single_query_one_round_iff_uniform_selector
-- name    : StudentTeacher976.Adaptivity.single_query_one_round_iff_uniform_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:44:51.855696+00:00
-- url     : https://prove2.me/theorems/4e9af62f-597c-5d17-895a-a0eb98a418eb
-- title:
--   One query in one round is exactly uniform selection for every fixed presentation
-- statement:
--   Fix a hierarchy level $i$, a total refutable relation $R$, and ANY faithful level-$i$ refutation presentation $P$ of this SAME relation. Then a uniform one-round, one-query winning student for this fixed presentation exists exactly when a uniform selector exists:
--
--   $$\begin{aligned}
--   &\exists f\quad\operatorname{UniformStudent}_i(f)\ \land\
--   \operatorname{StudentShape}(P,1,1,f)\ \land\
--   \operatorname{StudentWins}(P,1,1,f)\\
--   &\hspace{2em}\Longleftrightarrow\quad
--   \exists S\in\mathrm{FP}^{\Sigma_i^p}\quad\forall x\ R(x,S(x)).
--   \end{aligned}$$
--
--   No original-level decision procedure for the graph of $R$ is assumed. The presentation is fixed on both sides of the equivalence. Its refutation width may be arbitrary, including zero. The student's one program and clock work on every serialized input, and it emits an empty batch after its only round.
--
--   The forward direction extracts the single proposed candidate without needing to identify a correct candidate among several. The converse builds a uniform student directly from a selector. This identifies the exact no-interaction baseline of Definition 1.2 while preserving all operational shape conditions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §1.2.1 and Definition 1.2 pp.6–7: a single query in a single round provides no adaptive reply information. Derived exact fixed-presentation characterization, with no graph-decidability premise.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.single_query_one_round_iff_uniform_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R) :
    (∃ f : Student,UniformStudent i f ∧ StudentShape P (fun _ => 1) (fun _ => 1) f ∧
      StudentWins P (fun _ => 1) (fun _ => 1) f) ↔
    ∃ S : Word→Word,InFP i S ∧ ∀ x,R x (S x) := by sorry
