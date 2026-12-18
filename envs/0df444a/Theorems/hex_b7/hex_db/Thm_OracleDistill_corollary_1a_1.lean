-- Prove2me | Theorems.hex_b7.hex_db.Thm_OracleDistill_corollary_1a_1
-- name    : OracleDistill.corollary_1a_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:49:49.029557+00:00
-- url     : https://prove2.me/theorems/b7dbae8f-6acb-51ba-b880-c0719cd824aa
-- title:
--   Corollary 1a.1 — formal version of Theorem 1′: adversarial distillation with N^{H(α)+2α} ln(1/ϵ) queries
-- statement:
--   (Distillation under adversarial noise via Construction 3; arXiv:2609.31596v1, Corollary 1a.1, p. 43). For any `α ∈ (0, 0.16]` and sufficiently large `n`, the two-stage protocol with the query states of Construction 3 distills the family of weight-`⌊αn/2⌋` noisy Boolean oracles `Õ^adv_F` into `O_F` with precision `ϵ` and query complexity `T_OD = 2⌈(2/ξ(n)) · 2^{n(H(α)+2α)} ln(4/ϵ)⌉` (B57), where `ξ(n) ≥ 1` is any function with `log ξ(n) = o(n)`. The protocol has `L = ⌈(2/ξ(n)) 2^{n(H(α)+2α)} ln(4/ϵ)⌉` blocks (`T_OD = 2L`), `w* = 1`, any recovery channel satisfying (B22) for `r = ⌊αn⌋`; `n₀` depends only on `α` and `ξ`; `m ≥ 1`, `ϵ > 0`.
--
--   Differences from the source:
--   - reading: "the two-stage protocol with the query states of Construction 3" → twoStageAdv with the explicit seed c3Seed n α ξ, w* = 1, L = ⌈(2/ξ(n))2^{n(H(α)+2α)} ln(4/ϵ)⌉ and every recovery channel satisfying (B22) for r = ⌊αn⌋; reason: reading R7; L is (B57)/2 as printed (= ⌈(2/η)ln(4/ϵ)⌉ by Theorem 6)
--   - encoding: "for sufficiently large n" with m and ϵ arbitrary → ∃ n₀ (depending on α, ξ) ∀ n ≥ n₀ ∀ m ≥ 1 ∀ ϵ > 0; reason: the threshold on n comes from Theorem 6 only
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 1a.1, p. 43

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 1a.1** (Distillation under adversarial noise via Construction 3; arXiv:2609.31596v1,
Corollary 1a.1, p. 43). For any `α ∈ (0, 0.16]` and sufficiently large `n`, the two-stage protocol
with the query states of Construction 3 distills the family of weight-`⌊αn/2⌋` noisy Boolean oracles
`Õ^adv_F` into `O_F` with precision `ϵ` and query complexity
`T_OD = 2⌈(2/ξ(n)) · 2^{n(H(α)+2α)} ln(4/ϵ)⌉` (B57), where `ξ(n) ≥ 1` is any function with
`log ξ(n) = o(n)`.
The protocol has `L = ⌈(2/ξ(n)) 2^{n(H(α)+2α)} ln(4/ϵ)⌉` blocks (`T_OD = 2L`), `w* = 1`, any recovery
channel satisfying (B22) for `r = ⌊αn⌋`; `n₀` depends only on `α` and `ξ`; `m ≥ 1`, `ϵ > 0`. -/
theorem corollary_1a_1 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m : ℕ, 1 ≤ m → ∀ ϵ : ℝ, 0 < ϵ →
      ∀ Rec : Superop (QI n (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) × Bits n) (Bits n),
        IsChannel Rec →
        RecoveryIdentity (c3Seed n α ξ) (Nat.ceil (2 / ξ n * (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) *
          Real.log (4 / ϵ))) (Nat.floor (α * n)) Rec →
        ∀ E : (Bits n → Bits m) → Superop (Bits n) (Bits n),
          (∀ f, IsWeightNoise (Nat.floor (α * n / 2)) (E f)) →
          ∀ f : Bits n → Bits m,
            dnorm (twoStageAdv (c3Seed n α ξ) (Nat.ceil (2 / ξ n *
              (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (4 / ϵ))) 1 Rec
                (idxNoisyOracle (E f) f) - boolOracle f) ≤ ϵ := by sorry

end OracleDistill
