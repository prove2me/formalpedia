-- Prove2me | Theorems.hex_9e.hex_8b.Thm_ExpSchoolChoice_section_4_1_benchmark
-- name    : ExpSchoolChoice.section_4_1_benchmark
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:55.854305+00:00
-- url     : https://prove2.me/theorems/9e8b14ec-21f6-5e90-b858-0f5825ae54e0
-- title:
--   Section 4.1, truthful-reporting benchmark of the experimental market (corrected: eight, not six, JE students under the listed μ^RM)
-- statement:
--   For the experimental market under truthful reports:
--   - the DA outcome has average rank $49/18$ (printed $2.72$: $\lfloor 100\bar r\rfloor=272$), is not Pareto-efficient, and no student experiences justified envy;
--   - the EADA outcome has average rank $44/18$ (printed $2.44$), is Pareto-efficient, and exactly two students experience justified envy;
--   - every RM outcome (every matching minimizing total rank) has average rank $30/18$ (printed $1.66$), is Pareto-efficient and leaves some student with justified envy; Appendix A's $\mu^{RM}$ is such an outcome and exactly eight students experience justified envy under it;
--   - EADA can be profitably manipulated, and RM can be profitably manipulated: some student has a report under which her school in every rank-minimizing matching is, by her true preference, weakly better than her school in every truthful rank-minimizing matching, and strictly better for some pair.
--
--   Differences from the source:
--   - reading: average assigned ranks 2.72, 2.44, 1.66 → averageRank = 49/18, 44/18, 30/18 and ⌊100·averageRank⌋ = 272, 244, 166; reason: the printed figures are two-decimal truncations of Table 20's exact averages (1.66 is not the rounded 1.67)
--   - correction: RM generates justified envy for six students → exactly eight students experience justified envy under Appendix A's μ^RM, and every RM outcome has justified envy; reason: Table 20 (p. 44) reports 8 JE students for the μ^RM of Appendix A, which the text says is the allocation generated; recomputation from Tables 18–19 gives 8 (30 triples). Of the 95 rank-minimizing matchings, 35 have six JE students, so 'six' fits other RM draws but not the reported one
--   - generalization: the RM outcome (Appendix A's μ^RM) has average rank 1.66, is Pareto-efficient and generates justified envy → every rank-minimizing matching has average rank 30/18, is Pareto-efficient and is not stable; reason: RM selects a minimizer at random; the Lean covers every selection and specializes to μ^RM, which is also stated to be a minimizer
--   - reading: RM can be profitably manipulated → RMProfitablyManipulable: a report making the deviator's school in every RM outcome weakly better than in every truthful RM outcome, strictly for some pair; reason: RM is a lottery over minimizers; the pointwise reading 'worst outcome after the report strictly better than best truthful outcome' is false here (checked by enumeration), the dominance reading holds
--   - encoding: the DA and EADA outcomes → ∃ μ with da/eada = some ∘ μ; reason: the mechanisms are defined as procedures with Option outputs; the clause also asserts that they assign every student
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 4.1, p. 14

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Section 4.1, truthful-reporting benchmark of the experimental market** (corrected: eight,
not six, students with justified envy under the listed `μ^RM`) (Freer, Klein and Ortega,
Experimental School Choice with Parents, arXiv:2603.24615v1, Section 4.1, p. 14). For the
experimental market (Tables 18–19) under truthful reports:
* the DA outcome has average rank `49/18` (printed `2.72`, i.e. `⌊100·r̄⌋ = 272`), is not
  Pareto-efficient, and no student experiences justified envy;
* the EADA outcome has average rank `44/18` (printed `2.44`), is Pareto-efficient, and exactly
  two students experience justified envy;
* every RM outcome (every rank-minimizing matching) has average rank `30/18` (printed `1.66`), is
  Pareto-efficient and has a student with justified envy; the RM outcome `μ^RM` of Appendix A
  is rank-minimizing and exactly eight students experience justified envy under it (the text
  says six; Table 20 says 8);
* EADA can be profitably manipulated, and RM can be profitably manipulated (dominance reading:
  some student has a report under which her school in every rank-minimizing matching is weakly
  better, by her true preference, than in every truthful one, and strictly better for some
  pair).

**Formalization Note.** "Experiences justified envy" is the Section 3 notion (a blocking pair,
including the unfilled-seat clause) and is counted with `envyStudents`. The printed averages
are two-decimal truncations of the exact fractions, stated as `⌊100·r̄⌋`. The DA and EADA
outcomes are the mechanisms' outputs (`da`, `eada`), shown to assign every student. -/
theorem section_4_1_benchmark :
    (∃ μD : Fin 18 → Fin 7, da marketCap marketPref marketPri = (fun i => some (μD i)) ∧
      averageRank marketPref μD = 49 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μD⌋ = 272 ∧
      ¬ IsParetoEfficient marketCap marketPref μD ∧
      (envyStudents marketCap marketPref marketPri μD).card = 0) ∧
    (∃ μE : Fin 18 → Fin 7, eada marketCap marketPref marketPri = (fun i => some (μE i)) ∧
      averageRank marketPref μE = 44 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μE⌋ = 244 ∧
      IsParetoEfficient marketCap marketPref μE ∧
      (envyStudents marketCap marketPref marketPri μE).card = 2) ∧
    (∀ μ ∈ rmSet marketCap marketPref,
      averageRank marketPref μ = 30 / 18 ∧ ⌊(100 : ℚ) * averageRank marketPref μ⌋ = 166 ∧
      IsParetoEfficient marketCap marketPref μ ∧
      ¬ IsStable marketCap marketPref marketPri μ) ∧
    marketMuRM ∈ rmSet marketCap marketPref ∧
    (envyStudents marketCap marketPref marketPri marketMuRM).card = 8 ∧
    ProfitablyManipulable (fun P => eada marketCap P marketPri) marketPref ∧
    RMProfitablyManipulable marketCap marketPref := by sorry

end ExpSchoolChoice
