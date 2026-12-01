-- Prove2me | Theorems.hex_d2.hex_65.Thm_IncidenceWidthOneIPS_exact_minimum_degree
-- name    : IncidenceWidthOneIPS.exact_minimum_degree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:08:11.468446+00:00
-- url     : https://prove2.me/theorems/d265f4cc-a227-508b-bc0e-1ec2b4f39aa7
-- title:
--   Exact IPS degree for a long clause with opposing units
-- statement:
--   For every n ≥ 1, encode the unsatisfiable CNF (x₁ ∨ ⋯ ∨ xₙ) ∧ ⋀ᵢ ¬xᵢ over F₂ using one IPS placeholder for the long clause, one for each negative unit clause, and one for each Boolean axiom xᵢ²+xᵢ. Count total degree jointly in all original variables and placeholders, before Boolean reduction. The minimum degree of a formal IPS refutation is exactly n. The explicit formula circuit evaluates to C = y₀ + 1 + ∏ᵢ(1+yᵢ), is a refutation of degree at most n, and has size at most 4n+5. This claim is for the original indicator encoding only; it does not assert a lower bound after adding extension variables.
-- source:
--   P06 candidate event P06:370; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_85.hex_63.Def_T69P06LongClause

theorem IncidenceWidthOneIPS.exact_minimum_degree (n : ℕ) (hn : 0 < n) : IncidenceWidthOneIPS.CanonicalWitnessProperties n ∧ (∀ C : IncidenceWidthOneIPS.Poly n, IncidenceWidthOneIPS.IsRefutation C → n ≤ C.totalDegree) := by sorry
