-- Prove2me | Theorems.hex_cf.hex_a8.Thm_OracleDistill_theorem_6
-- name    : OracleDistill.theorem_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:32.359194+00:00
-- url     : https://prove2.me/theorems/cfa88a15-aad0-5f0b-9cee-1c6e7fc98e46
-- title:
--   Theorem 6 — Construction 3: EOC for ⌊αn⌋ errors with η = ξ(n)2^{−n(H(α)+2α)}
-- statement:
--   (Near-optimal query state construction; arXiv:2609.31596v1, Theorem 6, p. 71). For every constant `0 < α ≤ 0.16` and all sufficiently large `n`, there exists an `n`-qubit seed state `|Θ_s⟩` that satisfies the EOC (A2) for `r = ⌊αn⌋` errors and has matched query power `η = ξ(n) 2^{−n(H(α)+2α)}` (E1), where `ξ(n)` is any function with `ξ(n) ≥ 1` and `log ξ(n) = o(n)`. Stated for the explicit seed state of Construction 3 (Eqs. (E6), (E26)), which witnesses the existence.
--
--   Differences from the source:
--   - generalization: there exists an n-qubit seed state with the EOC and η = ξ(n)2^{−n(H(α)+2α)} → the explicit Construction 3 state c3Seed n α ξ (Eqs. (E6), (E26)) is a unit vector with these properties; reason: the explicit state is the one the proof constructs and implies the existence; reading R7 makes Lemma 34 and Corollary 19.1 refer to it
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 6, p. 71

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 6** (Near-optimal query state construction; arXiv:2609.31596v1, Theorem 6, p. 71). For
every constant `0 < α ≤ 0.16` and all sufficiently large `n`, there exists an `n`-qubit seed state
`|Θ_s⟩` that satisfies the EOC (A2) for `r = ⌊αn⌋` errors and has matched query power
`η = ξ(n) 2^{−n(H(α)+2α)}` (E1), where `ξ(n)` is any function with `ξ(n) ≥ 1` and
`log ξ(n) = o(n)`.
Stated for the explicit seed state of Construction 3 (Eqs. (E6), (E26)), which witnesses the
existence. -/
theorem theorem_6 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsUnitVec (c3Seed n α ξ) ∧ EOC (c3Seed n α ξ) (Nat.floor (α * n)) ∧
      matchedPower (c3Seed n α ξ) = ξ n * (2 : ℝ) ^ (-((n : ℝ) * (H2 α + 2 * α))) := by sorry

end OracleDistill
