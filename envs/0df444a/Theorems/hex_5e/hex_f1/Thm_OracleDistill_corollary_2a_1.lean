-- Prove2me | Theorems.hex_5e.hex_f1.Thm_OracleDistill_corollary_2a_1
-- name    : OracleDistill.corollary_2a_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:32.320539+00:00
-- url     : https://prove2.me/theorems/5ef1a70b-36e8-5452-8520-67c933bacd6e
-- title:
--   Corollary 2a.1 — Grover lower bound Ω̃(N^{H(α)}) at r = ⌊αn⌋
-- statement:
--   (Query complexity lower bound for distilling Grover oracles while correcting `r = ⌊αn⌋` errors; arXiv:2609.31596v1, Corollary 2a.1, p. 87). Any OD protocol as in Theorem 2a, with error weight `r = ⌊αn⌋` for a constant `α ∈ (0, 0.061]`, must satisfy `T_OD = Ω̃(N^{H(α)})` (F49). Encoding of `Ω̃`: there are `c > 0`, `k ≥ 0` and `n₀` (depending on `α`) with `T_OD ≥ c N^{H(α)}/n^k` for all `n ≥ n₀` and every such protocol.
--
--   Differences from the source:
--   - encoding: T_OD = Ω̃(N^{H(α)}) → ∃ c > 0, k ≥ 0, n₀ (depending on α) with T_OD ≥ c N^{H(α)}/n^k for n ≥ n₀; reason: reading R1 (Ω̃ encoding of the brief)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 2a.1, p. 87

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 2a.1** (Query complexity lower bound for distilling Grover oracles while correcting
`r = ⌊αn⌋` errors; arXiv:2609.31596v1, Corollary 2a.1, p. 87). Any OD protocol as in Theorem 2a, with
error weight `r = ⌊αn⌋` for a constant `α ∈ (0, 0.061]`, must satisfy `T_OD = Ω̃(N^{H(α)})` (F49).
Encoding of `Ω̃`: there are `c > 0`, `k ≥ 0` and `n₀` (depending on `α`) with
`T_OD ≥ c N^{H(α)}/n^k` for all `n ≥ n₀` and every such protocol. -/
theorem corollary_2a_1 (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 61 / 1000) :
    ∃ c k : ℝ, 0 < c ∧ 0 ≤ k ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → (Bits n → Bits 1) →
            Matrix (Kr n (Nat.floor (α * n))) (Kr n (Nat.floor (α * n))) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC (Nat.floor (α * n)) (Q.preProj f t) (C t f)) →
        c * (2 : ℝ) ^ ((n : ℝ) * H2 α) / (n : ℝ) ^ k ≤ T := by sorry

end OracleDistill
