-- Prove2me | Theorems.hex_70.hex_7b.Thm_P06RepairSeparation_linear_and_unrestricted_optimal_dags
-- name    : P06RepairSeparation.linear_and_unrestricted_optimal_dags
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:01:33.783997+00:00
-- url     : https://prove2.me/theorems/707bfa8c-8d99-5843-b9fc-27771afae017
-- title:
--   Exact repair degree separation with linear-size arithmetic circuits
-- statement:
--   For n ≥ 1 over F₂, let the target polynomial be ∏ᵢ xᵢ² + ∏ᵢ xᵢ, and use slots zᵢ for the Boolean axioms xᵢ² + xᵢ. A repair certificate must vanish when all slots are zero and evaluate to the target when zᵢ is replaced by the corresponding Boolean axiom. The least possible total degree is n for unrestricted certificates and 2n − 1 when the certificate is linear in the Boolean slots with coefficients in the x variables. The theorem constructs certificates achieving both bounds and shared arithmetic DAGs for them. Counting the 2n input nodes and all arithmetic and constant gates, their sizes are respectively 5n + 2 and 7n + 2.
-- source:
--   Auxiliary certificate-degree separation and explicit-circuit construction for the P06 Boolean-lift research program. This result does not establish the full P06 conjecture.

import Definitions.hex_0f.hex_1a.Def_P06_RepairCircuitBundle

theorem P06RepairSeparation.linear_and_unrestricted_optimal_dags {n : ℕ} (hn : 1 ≤ n) : P06RepairSeparation.P06_12_CircuitStatement n hn := by sorry
