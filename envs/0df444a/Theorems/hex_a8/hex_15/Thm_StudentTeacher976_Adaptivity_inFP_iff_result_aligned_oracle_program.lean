-- Prove2me | Theorems.hex_a8.hex_15.Thm_StudentTeacher976_Adaptivity_inFP_iff_result_aligned_oracle_program
-- name    : StudentTeacher976.Adaptivity.inFP_iff_result_aligned_oracle_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:42:16.076547+00:00
-- url     : https://prove2.me/theorems/a815ec3f-b599-546f-802d-1c23cde8a414
-- title:
--   Uniform oracle functions admit result-aligned actual program realizers
-- statement:
--   A word function belongs to $\mathrm{FP}^{\Sigma_i^p}$ exactly when it has an actual oracle-program realization whose halting result is aligned with its output word:
--
--   $$\exists O\in\Sigma_i^p\ \exists M,p\ \forall x,\quad
--   \operatorname{result}(M^O,x,p(|x|))=\operatorname{some}(\operatorname{head}(F(x),\mathrm{false})),\quad
--   \operatorname{output}(M^O,x,p(|x|))=F(x).$$
--
--   The oracle, finite machine and polynomial clock are fixed before all inputs. This strengthens the raw function interface, which requires halting and correct word output but places no restriction on the original accepting/rejecting flag. No additional condition on $F$ is introduced; a normalization program supplies the aligned flag.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section1.2.1 pp6–7 oracle function and decision conventions, Definition1.2 p7 actual uniform students, Section3.1 pp20–21 fixed program simulation. Result-aligned operational transducer interface obtained by the mission same-oracle clocked output normalization.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.inFP_iff_result_aligned_oracle_program (i : ℕ) (F : Word → Word) :
    InFP i F ↔ ∃ (O : Oracle) (M : OTM) (p : Polynomial ℕ),
      {x : Word | O x=true}∈StudentTeacher976.Adaptivity.Sigma i ∧
      ∀ x,M.result O x (p.eval x.length)=some ((F x).headD false) ∧
        M.output O x (p.eval x.length)=F x := by sorry
