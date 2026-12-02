-- Prove2me | Theorems.hex_6a.hex_ee.Thm_StudentTeacher976_Adaptivity_uniform_auxiliary_candidate_pool_consolidation
-- name    : StudentTeacher976.Adaptivity.uniform_auxiliary_candidate_pool_consolidation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:22:47.288952+00:00
-- url     : https://prove2.me/theorems/6aee14b3-a655-5035-84d6-5906bf0d44de
-- title:
--   Uniform consolidation of arbitrary raw witness-tuple candidate pools
-- statement:
--   Fix a hierarchy level $i$, a witness presentation $W$ of a language $L$, and any polynomial-time numerical function $r$. Let $R_{W,r}$ be the published raw auxiliary relation: a valid block input asks for witnesses at every positive coordinate, while a malformed raw input has the unique permitted empty answer.
--
--   There is one uniform function $M\in\mathrm{FP}^{\Sigma_i^p}$ such that, for every raw word $x$ and every finite list $B$ of proposed encoded answers,
--
--   $$\bigl(\exists y\in B\quad R_{W,r}(x,y)\bigr)
--   \quad\Longrightarrow\quad
--   R_{W,r}\bigl(x,M(\langle x,\langle B\rangle\rangle)\bigr).$$
--
--   The output may combine valid coordinate witnesses from different candidates; it need not be a member of $B$. Other pool entries may be malformed or have incorrect lengths. The one supplied valid member guarantees the required witnesses, while the construction always supplies exact-width fillers where needed.
--
--   No positivity, monotonicity, unboundedness or sublinear bound on $r$ is assumed for this consolidation operation. No relation-graph decider, language-hardness assumption, advice or efficient teacher is assumed. The same program handles arbitrary encoded inputs with a global polynomial clock.
--
--   This implements the coordinatewise combination used in §3.1 p20. Together with the conditional-certificate interfaces for two-round strategies, it allows parallel queries in two rounds for this relation to be consolidated to one query through a suitable faithful presentation. It does not assert a translation for arbitrarily many adaptive rounds.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19 (raw witness-tuple auxiliary task) and p20 (normalized student combines validated witnesses from simultaneous guesses); Definitions1.1–1.2 pp6–7. Derived uniform raw-pool implementation of that coordinate-combination operation, with malformed-input completion and exact polynomial witness widths.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_auxiliary_candidate_pool_consolidation (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃ M : Word→Word,InFP i M ∧ ∀ (x : Word) (B : List Word),
      (∃ y∈B,auxiliaryRelation W r x y) → auxiliaryRelation W r x (M (tup [x,tup B])) := by sorry
