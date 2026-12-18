-- Prove2me | Theorems.hex_c7.hex_72.Thm_ExpSchoolChoice_section_3_1_eada_example
-- name    : ExpSchoolChoice.section_3_1_eada_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:32.479437+00:00
-- url     : https://prove2.me/theorems/c7729ff9-e7a2-5068-b331-d87117138195
-- title:
--   Section 3.1, EADA example (Table 2) — EADA outcome, Pareto efficient
-- statement:
--   For the problem of Table 2, the simplified all-consent EADA outputs $\mu^{EADA}=(i_1\text{–}s_2,i_2\text{–}s_4,i_3\text{–}s_1,i_4\text{–}s_3)$, the ranks of $i_1,\dots,i_4$ under it are $(1,2,4,2)$, and $\mu^{EADA}$ is a Pareto-efficient matching.
--
--   Differences from the source:
--   - reading: rank profile (1, 2, 4, 2) → the student-by-student rank vector (rk_i1(μ(i1)), …, rk_i4(μ(i4))) = (1, 2, 4, 2); reason: in Section 3.1 the listed numbers are the four students' ranks (the Table 20 histogram of (1,2,4,2) would be (1,2,0,1))
--   - encoding: students i_1…i_n and schools s_1…s_m → Fin n and Fin m with i_k ↦ k−1, s_k ↦ k−1; reason: Lean convention; a relabelling, same instance
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 3.1, pp. 11–12

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Section 3.1, EADA example (Table 2)** (Freer, Klein and Ortega, Experimental School Choice
with Parents, arXiv:2603.24615v1, Section 3.1, pp. 11–12). For the problem of Table 2, the
simplified all-consent EADA outputs `μ^EADA = (i1–s2, i2–s4, i3–s1, i4–s3)`, the students' ranks
under it are `(1, 2, 4, 2)`, and `μ^EADA` is a Pareto-efficient matching.

**Formalization Note.** `i_k ↦ k − 1`, `s_k ↦ k − 1`. "Rank profile `(1, 2, 4, 2)`" is the
student-by-student rank vector, as in the DA example. -/
theorem section_3_1_eada_example :
    eada t2Cap t2Pref t2Pri = (fun i => some (t2MuEADA i)) ∧
    (fun i => rk (t2Pref i) (t2MuEADA i)) = ![1, 2, 4, 2] ∧
    IsMatching t2Cap t2MuEADA ∧
    IsParetoEfficient t2Cap t2Pref t2MuEADA := by sorry

end ExpSchoolChoice
