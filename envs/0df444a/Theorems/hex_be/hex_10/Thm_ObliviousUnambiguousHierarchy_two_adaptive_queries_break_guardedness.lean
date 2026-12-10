-- Prove2me | Theorems.hex_be.hex_10.Thm_ObliviousUnambiguousHierarchy_two_adaptive_queries_break_guardedness
-- name    : ObliviousUnambiguousHierarchy.two_adaptive_queries_break_guardedness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:33:38.385571+00:00
-- url     : https://prove2.me/theorems/be103b7d-193b-5482-87cc-44645923302c
-- title:
--   Two adaptive queries break guardedness: Theorem 4.1(ii): Sharp 1-vs-2 Guardedness Boundary (Explicit 2-Adaptive-Query Counterexample)
-- statement:
--   Theorem 4.1(ii): Sharp 1-vs-2 Guardedness Boundary (Explicit 2-Adaptive-Query Counterexample).
--       There exists a concrete promise problem `Π` and a 2-adaptive-query machine `M_2(O)` whose
--       first query `q1` is OUT OF PROMISE (`¬InPromise Prob q1`) and genuinely determines which second
--       query is made (`q2(false) ≠ q2(true)`), yet `M_2(O)` is 100% out-of-promise-invariant across
--       EVERY consistent oracle `O` of `Π`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.two_adaptive_queries_break_guardedness` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L680-L712

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.two_adaptive_queries_break_guardedness :
    ∃ (Prob : PromiseProb) (q1 q2False q2True : BitStr) (M2 : (BitStr → Bool) → Bool),
      (¬InPromise Prob q1) ∧
      (q2False ≠ q2True) ∧
      (∀ O, M2 O = if O q1 then O q2True else !(O q2False)) ∧
      (∀ O1 O2, Consistent Prob O1 → Consistent Prob O2 → M2 O1 = M2 O2) := by sorry
