-- Prove2me | Theorems.hex_b6.hex_d6.Thm_StudentTeacher976_Adaptivity_native_causal_transducer_answer_certificate
-- name    : StudentTeacher976.Adaptivity.native_causal_transducer_answer_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:01:55.988835+00:00
-- url     : https://prove2.me/theorems/b6d621d5-99c8-5de0-be6a-b591235d2c02
-- title:
--   Causal answer certificates for clocked oracle transducers
-- statement:
--   Fix a finite transition-table oracle machine $M$ and a polynomial deadline $p$. There exist three pure polynomial-time word programs $Q,D,U$ describing its causal queries, deadline decision bit and exact deadline work output.
--
--   The query program obeys prefix causality on every encoded input:
--
--   $$Q(\langle x,1^t,a\rangle)=Q(\langle x,1^t,a_{<t}\rangle).$$
--
--   For every Boolean oracle $O$ and every input $x$, there is an answer word $a$ of exactly $p(|x|)$ bits satisfying
--
--   $$a_t=O\bigl(Q(\langle x,1^t,a\rangle)\bigr)\qquad(t<p(|x|)).$$
--
--   For every oracle, input and answer word satisfying these consistency equations, the same three fixed programs give
--
--   $$D(\langle x,a\rangle)=[\operatorname{result}(M^O,x,p(|x|)).\operatorname{getD}(0)],$$
--
--   $$U(\langle x,a\rangle)=\operatorname{output}(M^O,x,p(|x|)).$$
--
--   Thus a polynomial causal transcript reconstructs both readouts of the actual machine, with no halting premise and no assumption on the computational complexity of the oracle. The helper programs themselves use no oracle and are polynomial time on all raw inputs.
--
--   **Formalization Note.** There is one answer slot per simulated machine-clock step. At steps where the machine does not use its oracle, the corresponding answer is harmless padding. These slots are internal machine simulation steps, not Student–Teacher rounds or parallel teacher queries. The decision readout is false both for rejection and for failure to halt by the deadline; the work-tape output word is preserved exactly. Query indices start at zero, and $1^t$ is their unary encoding.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p.7 (one uniform polynomial-time oracle student on prior histories), §3.1 pp.20–21, especially Algorithm1 p.21 (simulation of the fixed oracle program using supplied witnesses). Derived operational simulation interface: a clocked finite transducer has pure causal query and deadline readout functions from a polynomial oracle-answer transcript. Exact queries and tape outputs use the mission’s published finite transition-table machine semantics. This is distinct from the alternating-quantifier oracle_answer_certificate lemma.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.native_causal_transducer_answer_certificate (M : OTM) (p : Polynomial ℕ) :
    ∃ Q D U : Word → Word,
      ComputableTidilyInPolyTime Q encBits encBits ∧
      ComputableTidilyInPolyTime D encBits encBits ∧
      ComputableTidilyInPolyTime U encBits encBits ∧
      (∀ (x a : Word) (t : ℕ),Q (tup [x,List.replicate t true,a])=
        Q (tup [x,List.replicate t true,a.take t])) ∧
      (∀ (O : Oracle) (x : Word),∃ a : Word,a.length=p.eval x.length ∧
        ∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) ∧
      ∀ (O : Oracle) (x a : Word),
        (∀ t<p.eval x.length,a.getD t false=O (Q (tup [x,List.replicate t true,a]))) →
        D (tup [x,a])=[(M.result O x (p.eval x.length)).getD false] ∧
        U (tup [x,a])=M.output O x (p.eval x.length) := by sorry
