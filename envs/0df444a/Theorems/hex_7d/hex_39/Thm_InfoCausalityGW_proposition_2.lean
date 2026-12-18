-- Prove2me | Theorems.hex_7d.hex_39.Thm_InfoCausalityGW_proposition_2
-- name    : InfoCausalityGW.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:08.702218+00:00
-- url     : https://prove2.me/theorems/7d39b02f-4fbb-5999-a50b-1af99dde083c
-- title:
--   Proposition 2 — P_m ∉ Q_c
-- statement:
--   For every $m\ge2$, $P_m\notin Q_c$.
--
--   Differences from the source:
--   - encoding: Q_c: tr(ρ A_{a|x} B_{b|y}) with a state ρ on one Hilbert space → a unit vector ψ in a complex Hilbert space H : Type, POVMs as positive operators summing to 1, commuting across parties; reason: a density operator is purified on H ⊗ ℓ² with the operators tensored by 1; same set
--   - encoding: inputs x, y ∈ {1, …, m} (Sec. IV) → inputs Fin m, index i read as the label i + 1; reason: relabelling; same instances
-- source:
--   arXiv:2610.06604v1, Proposition 2, p. 8

import Mathlib
import Definitions.hex_e2.hex_c0.Def_InfoCausalityGW_Examples

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Proposition 2** (arXiv:2610.06604v1, p. 8). For every `m ≥ 2`, `P_m ∉ Q_c`. -/
theorem proposition_2 (m : ℕ) (hm : 2 ≤ m) : Pm m ∉ QuantumCommuting := by sorry

end InfoCausalityGW
