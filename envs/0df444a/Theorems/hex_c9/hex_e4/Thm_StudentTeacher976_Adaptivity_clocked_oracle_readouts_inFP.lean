-- Prove2me | Theorems.hex_c9.hex_e4.Thm_StudentTeacher976_Adaptivity_clocked_oracle_readouts_inFP
-- name    : StudentTeacher976.Adaptivity.clocked_oracle_readouts_inFP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:57:00.646892+00:00
-- url     : https://prove2.me/theorems/c9e4e2ab-2a3e-5e4a-857a-d4a8a84152e4
-- title:
--   Clocked oracle result and output have uniform realizers at the same hierarchy level
-- statement:
--   Let $O$ be a fixed Boolean oracle whose language lies in $\Sigma_i^p$. Fix any finite transition-table oracle machine $M$ and polynomial clock $p$. Both of the deadline readouts have uniform realizers in $\mathrm{FP}^{\Sigma_i^p}$:
--
--   $$x\longmapsto[(\operatorname{result}(M^O,x,p(|x|))).\operatorname{getD}(\mathrm{false})],\qquad x\longmapsto\operatorname{output}(M^O,x,p(|x|)).$$
--
--   The result is emitted as one bit; if the original machine has not accepted or rejected by the deadline, the result bit is false. The other function returns its exact work-tape output word at that deadline. No halting premise on $M$ is required. Each realizing oracle program has one globally polynomial clock and halts on every input, including malformed encodings and the empty input.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 polynomial-time oracle students and Section3.1 pp20–21 Algorithm1 simulating their fixed programs; AppendixA pp39–40 uniform polynomial clocks. Operational deadline-realization supporting lemma. Oracle substitution context: Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.clocked_oracle_readouts_inFP (i : ℕ) (O : Oracle)
    (hO : {q : Word | O q = true} ∈ StudentTeacher976.Adaptivity.Sigma i)
    (M : OTM) (p : Polynomial ℕ) :
    InFP i (fun x => [(M.result O x (p.eval x.length)).getD false]) ∧
    InFP i (fun x => M.output O x (p.eval x.length)) := by sorry
