-- Prove2me | Theorems.hex_50.hex_e1.Thm_P06StarDefinitions_exactStarDegree
-- name    : P06StarDefinitions.exactStarDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:10:50.806639+00:00
-- url     : https://prove2.me/theorems/50e1e7b7-80a1-5754-a0b5-8e285b397d32
-- title:
--   Prefix definitions preserve the exact IPS degree of the star CNF
-- statement:
--   For m ≥ 1, consider the F₂ CNF with unit clause (x), branch clauses (¬x ∨ ¬yᵢ), and the retained wide fallback clause (¬x ∨ y₁ ∨ ⋯ ∨ yₘ). Add, without replacing or deleting any of those clauses, the standard three-clause truth-table encoding of each prefix definition pᵢ = pᵢ₋₁(1+yᵢ), with p₀ fixed to 1. Treat all source variables and all original-clause, definition-clause, and Boolean-axiom placeholders as independent variables in one free multivariate polynomial ring. An IPS certificate must satisfy both exact formal substitution identities C(v,0)=0 and C(v,f(v))=1; degree is the joint total degree in source variables and placeholders. The minimum such degree is exactly m. The upper bound is witnessed by a shared-prefix certificate DAG with O(m) arithmetic gates. No short derived fallback clause is added.
-- source:
--   P06 candidate event P06:409; underlying star family P06:408; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_4a.hex_2f.Def_T69P06StarDefinitions

theorem P06StarDefinitions.exactStarDegree : P06StarDefinitions.exactStarDegreeStatement := by sorry
