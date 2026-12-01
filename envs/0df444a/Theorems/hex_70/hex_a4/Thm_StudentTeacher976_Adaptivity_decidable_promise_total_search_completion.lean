-- Prove2me | Theorems.hex_70.hex_a4.Thm_StudentTeacher976_Adaptivity_decidable_promise_total_search_completion
-- name    : StudentTeacher976.Adaptivity.decidable_promise_total_search_completion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:51:57.867766+00:00
-- url     : https://prove2.me/theorems/70a4a160-7cb2-5bad-9a73-9771b4a19027
-- title:
--   Total verifier-search completion on a decidable promise
-- statement:
--   Let $V$ be a language in $\Delta_{i+1}^p$ and let $T(x,y)$ be a word search relation. Assume that its guarded graph
--
--   $$\{\langle x,y\rangle:x\in V\ \land\ T(x,y)\}$$
--
--   also belongs to $\Delta_{i+1}^p$. Suppose $T$ is total on $V$, and a polynomial $b$ bounds every permitted answer on that promise:
--
--   $$x\in V\Longrightarrow\exists y\;T(x,y),\qquad
--   x\in V\land T(x,y)\Longrightarrow |y|\le b(|x|).$$
--
--   There exists a total search relation $U$ with a $\Delta_{i+1}^p$ graph and the same answer bound $b$, satisfying
--
--   $$U(x,y)\Longleftrightarrow
--   (x\in V\land T(x,y))\ \lor\ (x\notin V\land y=\varepsilon),$$
--
--   where $\varepsilon$ denotes the empty word. Moreover,
--
--   $$\begin{aligned}
--   &\exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x\;U(x,F(x))\\
--   &\quad\Longleftrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x\in V\;T(x,F(x)).
--   \end{aligned}$$
--
--   On the right, the program is still required to halt within one fixed polynomial clock on every input; only its answer correctness is restricted to $V$. No condition is imposed on $T$ off the promise. The result completes verifier-search tasks on verifiable promises without introducing an oracle level or supplying a selector from totality alone. Empty inputs, empty outputs and a zero answer bound are included.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.1 p.6 (totality and polynomial answer bounds on all inputs), Definition 1.2 p.7 and §3.1 pp.19–20 (verification and use of supplied refutations). Derived total-verifier completion for a decidable promise, used to expose the selector assumption in the mission refutation-translation reduction; not a separately numbered claim of the source.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.decidable_promise_total_search_completion (i : ℕ) (V : Language) (T : SearchRelation)
    (hV : V∈Delta i)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ x∈V ∧ T x y}∈Delta i)
    (htotal : ∀ x,x∈V → ∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,x∈V → T x y → y.length ≤ b.eval x.length) :
    ∃ U : SearchRelation,
      {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
      (∀ x,∃ y,U x y) ∧
      (∀ x y,U x y → y.length ≤ b.eval x.length) ∧
      (∀ x y,U x y ↔ (x∈V ∧ T x y) ∨ (x∉V ∧ y=[])) ∧
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,U x (F x)) ↔
        ∃ F : Word → Word,InFP i F ∧ ∀ x,x∈V → T x (F x)) := by sorry
