-- Prove2me | Theorems.hex_5b.hex_7e.Thm_StudentTeacher976_Adaptivity_uniform_reachable_teacher_selector
-- name    : StudentTeacher976.Adaptivity.uniform_reachable_teacher_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:46.002625+00:00
-- url     : https://prove2.me/theorems/5b7edafd-591f-58db-8f47-e1a9f5b76470
-- title:
--   A computable teacher honest on the actual run yields a selector
-- statement:
--   Fix a hierarchy level $i$, a faithful refutation presentation $P$ of a total polynomially bounded search relation $R$, and a uniform winning student $f$ with polynomial-time length functions $r,q$. Let $\varphi$ be the presentation test, and let $b(|x|)$ be its exact refutation width.
--
--   Suppose a teacher $\tau(x,C)$ is computed by one fixed $\mathrm{FP}^{\Sigma_i^p}$ program on encoded inputs and candidate batches. Define the actual reply history recursively by
--
--   $$
--   H_0(x)=[],\qquad H_{t+1}(x)=H_t(x)\mathbin{+\!+}[\tau(x,f(x,t,H_t(x)))].
--   $$
--
--   At every actual round within the resource budget, assume the returned batch has exactly $q(\max\{1,|x|\})$ replies, each of length $b(|x|)$. Require pointwise honesty only for the checks made along this actual run: if its $j$th candidate $y$ passes against its corresponding reply $z$, then
--
--   $$
--   \varphi(x,y,z)\quad\Longrightarrow\quad R(x,y).
--   $$
--
--   Then $R$ has a uniform selector:
--
--   $$
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x\ R(x,F(x)).
--   $$
--
--   The teacher need not be legal or honest on candidate batches outside the actual trajectory. Pointwise honesty certifies the particular passing candidate, rather than merely asserting that some candidate in its batch is valid. No decision procedure for the graph of $R$ is assumed.
--
--   This derived operational witnessing lemma isolates the computational content of simulating a winning game against an explicitly computable teacher. The source permits unrestricted teachers; the teacher program here is an additional hypothesis, not part of the game definition.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and §3.1 pp19–21 (causal student/teacher interaction and verification during simulation). Derived operational witnessing consequence with explicitly computable teacher and pointwise honesty restricted to the actual run; these are additional premises, not restrictions on the source model.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_reachable_teacher_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word, InFP i T ∧
      ∀ x C, T (tup [x,tup C]) = tup (teacher x C))
    (H : Word → ℕ → List (List Word))
    (hH0 : ∀ x, H x 0 = [])
    (hHsucc : ∀ x t, H x (t+1) = H x t ++ [teacher x (f x t (H x t))])
    (hwidth : ∀ x t, t < resource r x.length →
      (teacher x (f x t (H x t))).length = resource q x.length ∧
      ∀ z ∈ teacher x (f x t (H x t)), z.length = P.refutationLength.eval x.length)
    (hsound : ∀ x t, t < resource r x.length → ∀ j, j < resource q x.length →
      P.test x ((f x t (H x t)).getD j [])
        ((teacher x (f x t (H x t))).getD j []) →
      R x ((f x t (H x t)).getD j [])) :
    ∃ F : Word → Word, InFP i F ∧ ∀ x, R x (F x) := by sorry
