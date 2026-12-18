-- Prove2me | Theorems.hex_d2.hex_8d.Thm_ExpSchoolChoice_section_3_1_da_example
-- name    : ExpSchoolChoice.section_3_1_da_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:21:26.133955+00:00
-- url     : https://prove2.me/theorems/d28d3789-bba2-59aa-8ed7-689b4c09cb8b
-- title:
--   Section 3.1, DA example (Table 2) — DA outcome, stable but not Pareto efficient
-- statement:
--   For the problem of Table 2 (one seat per school): DA outputs $\mu^{DA}=(i_1\text{–}s_3,i_2\text{–}s_4,i_3\text{–}s_1,i_4\text{–}s_2)$; the ranks of $i_1,\dots,i_4$ under $\mu^{DA}$ are $(2,2,4,3)$; $\mu^{DA}$ is a stable matching and is not Pareto efficient; exchanging the schools of $i_2$ and $i_4$ gives a matching in which both strictly improve and every other student keeps her school, and that matching is not stable (footnote 4).
--
--   Differences from the source:
--   - reading: rank profile (2, 2, 4, 3) → the student-by-student rank vector (rk_i1(μ(i1)), …, rk_i4(μ(i4))) = (2, 2, 4, 3); reason: in Section 3.1 the listed numbers are the four students' ranks (the Table 20 histogram of (2,2,4,3) would be (0,2,1,1))
--   - encoding: students i_1…i_n and schools s_1…s_m → Fin n and Fin m with i_k ↦ k−1, s_k ↦ k−1; reason: Lean convention; a relabelling, same instance
-- source:
--   Freer, Klein and Ortega, Experimental School Choice with Parents, arXiv:2603.24615v1, Section 3.1, pp. 10–11 and footnote 4

import Mathlib
import Definitions.hex_db.hex_7f.Def_SchoolChoice_TTC_Model
import Definitions.hex_05.hex_59.Def_ExpSchoolChoice_Model
import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances

namespace ExpSchoolChoice

open SchoolChoice.TTC

/-- **Section 3.1, DA example (Table 2)** (Freer, Klein and Ortega, Experimental School Choice
with Parents, arXiv:2603.24615v1, Section 3.1, pp. 10–11, with footnote 4). For the problem of
Table 2 (one seat per school):
* DA outputs `μ^DA = (i1–s3, i2–s4, i3–s1, i4–s2)`;
* the students' ranks under `μ^DA` are `(2, 2, 4, 3)` (for `i1, i2, i3, i4`);
* `μ^DA` is a stable matching and is not Pareto efficient;
* exchanging the assignments of `i2` and `i4` gives a matching in which both strictly improve
  and every other student keeps her school, and this matching is not stable (footnote 4).

**Formalization Note.** `i_k ↦ k − 1`, `s_k ↦ k − 1` (so `i2 = 1`, `i4 = 3`). The paper calls
`(2, 2, 4, 3)` a "rank profile"; in Section 3.1 it lists `rk_i(μ(i))` student by student (the
histogram reading of Table 20 would be `(0, 2, 1, 1)`), so it is stated as the rank vector.
The exchange is `μ^DA ∘ swap i2 i4`. -/
theorem section_3_1_da_example :
    da t2Cap t2Pref t2Pri = (fun i => some (t2MuDA i)) ∧
    (fun i => rk (t2Pref i) (t2MuDA i)) = ![2, 2, 4, 3] ∧
    IsMatching t2Cap t2MuDA ∧
    IsStable t2Cap t2Pref t2Pri t2MuDA ∧
    ¬ IsParetoEfficient t2Cap t2Pref t2MuDA ∧
    IsMatching t2Cap (t2MuDA ∘ Equiv.swap 1 3) ∧
    t2Pref 1 ((t2MuDA ∘ Equiv.swap 1 3) 1) < t2Pref 1 (t2MuDA 1) ∧
    t2Pref 3 ((t2MuDA ∘ Equiv.swap 1 3) 3) < t2Pref 3 (t2MuDA 3) ∧
    (∀ i : Fin 4, i ≠ 1 → i ≠ 3 → (t2MuDA ∘ Equiv.swap 1 3) i = t2MuDA i) ∧
    ¬ IsStable t2Cap t2Pref t2Pri (t2MuDA ∘ Equiv.swap 1 3) := by sorry

end ExpSchoolChoice
