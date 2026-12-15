-- Prove2me | Theorems.hex_a4.hex_82.Thm_OracleDistill_corollary_36_1
-- name    : OracleDistill.corollary_36_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:31.967882+00:00
-- url     : https://prove2.me/theorems/a48287a9-35e2-513e-8e48-ffa1dd6b8a7e
-- title:
--   Corollary 36.1 — EOC states have query power ≤ 1/Mr on every bitstring (η ≤ M_r⁻¹)
-- statement:
--   (Query power of a single query state; arXiv:2609.31596v1, Corollary 36.1, p. 82). Every state `|Θ⟩` that satisfies the EOC (A2) for `r` errors obeys, for every `z ∈ {0,1}^n`, `⟨Θ|Π_z|Θ⟩ ≤ 1/M_r` (F12). In particular, any family of query states satisfying the EOC has matched query power `η ≤ M_r^{−1}`.
--
--   Differences from the source:
--   - encoding: "any family of query states satisfying the EOC has η ≤ M_r^{−1}" → for every family Θq x with EOC, ⨅_x |⟨x|Θq x⟩|² ≤ 1/M_r; reason: η = min_x η_x (Eq. (16))
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 36.1, p. 82

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 36.1** (Query power of a single query state; arXiv:2609.31596v1, Corollary 36.1,
p. 82). Every state `|Θ⟩` that satisfies the EOC (A2) for `r` errors obeys, for every
`z ∈ {0,1}^n`, `⟨Θ|Π_z|Θ⟩ ≤ 1/M_r` (F12). In particular, any family of query states satisfying the
EOC has matched query power `η ≤ M_r^{−1}`. -/
theorem corollary_36_1 {n : ℕ} (r : ℕ) :
    (∀ Θ : Bits n → ℂ, EOC Θ r → ∀ z : Bits n, ‖Θ z‖ ^ 2 ≤ 1 / (Mr n r : ℝ)) ∧
    (∀ Θq : Bits n → Bits n → ℂ, (∀ x, EOC (Θq x) r) →
      (⨅ x : Bits n, ‖Θq x x‖ ^ 2) ≤ 1 / (Mr n r : ℝ)) := by sorry

end OracleDistill
