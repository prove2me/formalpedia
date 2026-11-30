-- Prove2me | Theorems.hex_4d.hex_fd.Thm_StudentTeacher976_Adaptivity_uniform_student_legal_output_bounds
-- name    : StudentTeacher976.Adaptivity.uniform_student_legal_output_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T08:56:11.674963+00:00
-- url     : https://prove2.me/theorems/4dfd1e9a-1b50-5178-8e4c-8c70e0b026ff
-- title:
--   Uniform candidate bounds on every legal polynomial-resource history
-- statement:
--   Fix a hierarchy level $i$, a uniform oracle student $f$, polynomial-time unary round and query functions $r,q$, and an exact reply-width polynomial $c$. Write $\rho(n)=r(\max(1,n))$ and $\kappa(n)=q(\max(1,n))$. There is one polynomial $d$, chosen before the input and history, such that for every input $x$, round $t<\rho(|x|)$ and legal prior history $H$ with $t$ batches of $\kappa(|x|)$ replies, each of length $c(|x|)$,
--
--   $$|\langle f(x,t,H)\rangle|\le d(|x|),\qquad
--   \forall y\in f(x,t,H):\ |y|\le d(|x|).$$
--
--   The first estimate bounds the entire encoded output batch, so it also controls its total size. No winning condition, teacher-honesty assumption or prescribed output-batch arity is required. The proof converts the polynomial bounds on legal structured inputs into bounds in the original input length. This makes the candidate-length obligation in uniform resource simulations follow from the actual program rather than an additional estimate on valid answers.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 (uniform polynomial-time student and bounded replies), Section3.1 pp19–20 (polynomially many polynomial-length candidate tuples and prior counterexamples). Derived operational size estimate for the published self-delimiting student interface, without changing the raw resource length.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_student_legal_output_bounds (i : ℕ) (f : Student) (hf : UniformStudent i f)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (c : Polynomial ℕ) :
    ∃ d : Polynomial ℕ, ∀ x t H, t < resource r x.length →
      HistoryShape t (resource q x.length) (c.eval x.length) H →
      (tup (f x t H)).length ≤ d.eval x.length ∧
        ∀ y ∈ f x t H, y.length ≤ d.eval x.length := by sorry
