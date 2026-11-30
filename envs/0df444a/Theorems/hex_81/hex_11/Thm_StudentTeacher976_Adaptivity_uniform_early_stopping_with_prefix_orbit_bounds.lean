-- Prove2me | Theorems.hex_81.hex_11.Thm_StudentTeacher976_Adaptivity_uniform_early_stopping_with_prefix_orbit_bounds
-- name    : StudentTeacher976.Adaptivity.uniform_early_stopping_with_prefix_orbit_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:15:38.863238+00:00
-- url     : https://prove2.me/theorems/81110bea-7ffa-57b9-88c1-6f0bf649fd2c
-- title:
--   Uniform stopped simulation needs state bounds only through first success
-- statement:
--   Fix a hierarchy level $i$, uniform oracle functions $F$ and $C$, and a polynomial-time initializer assigning each input $x$ a unary step budget $N(x)$ and initial state $a(x)$. Let $D$ be any set of inputs, with no decidability assumption. Suppose one polynomial $B$ bounds every original-orbit state reached before any earlier stopping test has succeeded:
--
--   $$x\in D,\quad j\le N(x),\quad\forall k<j\;C(F^k(a(x)))_0=0\quad\Longrightarrow\quad |F^j(a(x))|\le B(|x|).$$
--
--   Here the subscript denotes the first output bit, with an empty output read as false. Define the stopped step to preserve states where $C$ succeeds and otherwise apply $F$.
--
--   There is one globally clocked function $G\in\mathrm{FP}^{\Sigma_i^p}$ agreeing on $D$ with $N(x)$ iterations of the stopped step. For every $x\in D$, there is an index $j\le N(x)$ such that
--
--   $$G(x)=F^j(a(x)),\qquad j=N(x)\ \lor\ C(F^j(a(x)))_0=1,$$
--
--   and all stopping tests at earlier indices are false. The bound includes the state of the first successful test. Original-orbit states after success need satisfy no size bound. This is the clocking interface for simulations which cease as soon as a witness or passing query is found.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp20–21 terminal handling and Algorithm1 stopping on a valid witness; Definition1.2 p7 uniform student computation. Derived operational bounded-simulation lemma for clocked oracle realizers, imposing size bounds only through the first stopping state.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_early_stopping_with_prefix_orbit_bounds (i : ℕ) (F C : Word → Word)
    (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,
      (∀ k<j,(C (F^[k] (prep x).2)).headD false=false) →
      (F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFP i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by sorry
