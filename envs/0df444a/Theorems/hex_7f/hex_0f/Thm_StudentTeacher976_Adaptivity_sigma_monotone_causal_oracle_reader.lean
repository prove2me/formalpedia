-- Prove2me | Theorems.hex_7f.hex_0f.Thm_StudentTeacher976_Adaptivity_sigma_monotone_causal_oracle_reader
-- name    : StudentTeacher976.Adaptivity.sigma_monotone_causal_oracle_reader
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:47:12.498825+00:00
-- url     : https://prove2.me/theorems/7f0ff0dc-0591-575c-bb84-73f03f1c401a
-- title:
--   Sigma closure for monotone causal oracle readers
-- statement:
--   Fix a hierarchy level $i$. Let $O$ be a Boolean oracle whose positive language belongs to $\Sigma_{i+1}^p$. Consider a causal reader with two fixed $\mathrm{FP}^{\Sigma_i^p}$ programs: a query program $G$ and an acceptance program $F$. Fix a polynomial $p$ with natural coefficients.
--
--   For input $x$, start with an empty answer word. At step $t<p(|x|)$, ask
--
--   $$G(\langle x,1^t,a_{<t}\rangle)$$
--
--   and append its oracle answer. Write $a_A(x)$ for the resulting $p(|x|)$-bit word when the reader uses a Boolean oracle $A$. Assume that acceptance is monotone under enlarging the oracle set: for all Boolean oracles $A,B$ with $A\subseteq B$ and all $x$,
--
--   $$F(\langle x,a_A(x)\rangle)_0=1\quad\Longrightarrow\quad F(\langle x,a_B(x)\rangle)_0=1.$$
--
--   Then
--
--   $$\{x:F(\langle x,a_O(x)\rangle)_0=1\}\in\Sigma_{i+1}^p.$$
--
--   This extends positive query aggregation to causal adaptive queries. The acceptance-monotonicity hypothesis concerns the whole reader, rather than asserting that its query list is independent of earlier answers. Oracles in that hypothesis are arbitrary mathematical Boolean functions. Only $G$ and $F$ have original-level polynomial-time realizations.
--
--   **Formalization Note.** Each program is globally clocked on every raw encoded input. Query indices begin at zero, and $1^t$ denotes their unary encoding. The output bit defaults to false for an empty output word. The polynomial may vanish, in which case the answer trace is empty. No computational bound is imposed on $O$, and no deterministic lower-level recognition or presentation translator is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 (causal interaction and fixed uniform student), §3.1 pp.19–21 (adaptive simulation and positive witness checks), especially Algorithm1 p.21. Derived positive-oracle simulation interface: an explicit monotonicity condition on acceptance permits certification of positive query answers without certificates for negative answers. It generalizes the nonadaptive positive-support aggregation used for the existing uniform parallel-query closure, and does not claim that an arbitrary faithful presentation satisfies this monotonicity.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.sigma_monotone_causal_oracle_reader (i : ℕ) (O : Word → Bool) (hO : {w : Word | O w=true}∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (G F : Word → Word) (hG : InFP i G) (hF : InFP i F) (p : Polynomial ℕ)
    (hmono : ∀ (A B : Word → Bool),(∀ w,A w=true → B w=true) → ∀ x : Word,
      (F (tup [x,(List.range (p.eval x.length)).foldl (fun a t => a++[A (G (tup [x,List.replicate t true,a]))]) []])).headD false=true →
      (F (tup [x,(List.range (p.eval x.length)).foldl (fun a t => a++[B (G (tup [x,List.replicate t true,a]))]) []])).headD false=true) :
    {x : Word | (F (tup [x,(List.range (p.eval x.length)).foldl (fun a t => a++[O (G (tup [x,List.replicate t true,a]))]) []])).headD false=true}∈StudentTeacher976.Adaptivity.Sigma (i+1) := by sorry
