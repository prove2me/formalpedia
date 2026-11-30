-- Prove2me | Theorems.hex_57.hex_0c.Thm_StudentTeacher976_Adaptivity_zero_width_game_selector
-- name    : StudentTeacher976.Adaptivity.zero_width_game_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T01:11:58.074966+00:00
-- url     : https://prove2.me/theorems/570cfbaf-5f1e-5410-b154-ef8285dc95a5
-- title:
--   Zero-width winning games yield selectors at the same oracle level
-- statement:
--   Fix a hierarchy level $i$ and a faithful refutable presentation $P$ of a total bounded relation $R$. Suppose the refutation-width polynomial of $P$ is zero. Let $r$ and $q$ be unary polynomial-time length functions. If one uniform level-$i$ student has the prescribed shape and wins the game for $P$ with budgets $r,q$, then there is a uniform level-$i$ selector:
--
--   $$
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\;\forall x\;R(x,F(x)).
--   $$
--
--   The same oracle level is retained. No monotonicity, unboundedness or positivity assumption on the length functions is needed in addition to the stated shape and winning hypotheses. Their values on the empty input use the published resource convention.
--
--   Zero-width replies carry no information: the empty word is the only legal reply. Faithfulness supplies correctness of the empty-reply test. No assumption about the test on illegal replies, and no separate graph-decidability assumption, is required. This is the zero-width case of Definitions 1.1–1.2 and a reusable boundary case for presentation-dependent game costs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7. Derived zero-refutation-width boundary case of the stated game definition, not a separately numbered assertion of the source. Operational simulation follows the uniform fixed-teacher methodology of Section3.1 pp.20–21 (Algorithm1).

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.zero_width_game_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hzero : P.refutationLength = 0)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) :
    ∃ F : Word → Word, InFP i F ∧ ∀ x, R x (F x) := by sorry
