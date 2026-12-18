-- Prove2me | Theorems.hex_67.hex_8b.Thm_OracleDistill_theorem_4a
-- name    : OracleDistill.theorem_4a
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:05.759381+00:00
-- url     : https://prove2.me/theorems/678b43bc-6e8d-590b-9136-265a945e6a5a
-- title:
--   Theorem 4a — fractional oracles under two-sided noise: precision ϵ with total evolution time 2πL
-- statement:
--   (Distillation of fractional Boolean oracles under two-sided i.i.d. depolarizing noise; arXiv:2609.31596v1, Theorem 4a, p. 100). For any constant `γ ∈ (0, 1)`, any precision `ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant per-qubit error rate `p < p_th(γ, ν)`, any angle `θ = π/J ≤ θ_th` with integer `J` and `θ_th = 3ϵ/(8m(n+m)pL)`, `L = ⌈(48(9 − 4p)/(3 − 4p)²) N^γ ln(24m/ϵ)⌉` (H16), and all sufficiently large `n`, there exists a protocol that distills the family of two-sided i.i.d.-depolarizing fractional oracles `Õ^frac_F(θ)` (per-layer rate `p_θ = p/(2J)`, Eq. (H3)) into `O_F` with precision `ϵ` and total evolution time `θT^frac_OD = 2πL` (H17), i.e. `T^frac_OD = 2πL/θ = 2JL`. Encoding: `θ ≤ θ_th` is written `θ · 8m(n+m)pL ≤ 3ϵ` (at `p = 0`, `θ_th = +∞`: every `J`); the protocol is an OD protocol of Eq. (9); `p ≥ 0`, `ν` real, `m(n) ≥ 1`.
--
--   Differences from the source:
--   - reading: θ = π/J ≤ θ_th = 3ϵ/(8m(n+m)pL); at p = 0, θ_th = 3ϵ/0 → θ · 8m(n+m)pL ≤ 3ϵ; reason: reading R2: at p = 0 the threshold is +∞ (every J), as the proof's error term 2L·Jδ_frac = 0; for p > 0 the two forms agree (L ≥ 1)
--   - encoding: "there exists a protocol … total evolution time 2πL" → ∃ an OD protocol of Eq. (9) with T = 2JL queries (θT = 2πL); reason: definition of an OD protocol (Sec. III); 0 ≤ p, a real ν with decayRate ϵ = ν, m(n) ≥ 1
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 4a, p. 100

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 4a** (Distillation of fractional Boolean oracles under two-sided i.i.d. depolarizing
noise; arXiv:2609.31596v1, Theorem 4a, p. 100). For any constant `γ ∈ (0, 1)`, any precision
`ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant per-qubit
error rate `p < p_th(γ, ν)`, any angle `θ = π/J ≤ θ_th` with integer `J` and
`θ_th = 3ϵ/(8m(n+m)pL)`, `L = ⌈(48(9 − 4p)/(3 − 4p)²) N^γ ln(24m/ϵ)⌉` (H16), and all sufficiently
large `n`, there exists a protocol that distills the family of two-sided i.i.d.-depolarizing
fractional oracles `Õ^frac_F(θ)` (per-layer rate `p_θ = p/(2J)`, Eq. (H3)) into `O_F` with precision
`ϵ` and total evolution time `θT^frac_OD = 2πL` (H17), i.e. `T^frac_OD = 2πL/θ = 2JL`.
Encoding: `θ ≤ θ_th` is written `θ · 8m(n+m)pL ≤ 3ϵ` (at `p = 0`, `θ_th = +∞`: every `J`); the
protocol is an OD protocol of Eq. (9); `p ≥ 0`, `ν` real, `m(n) ≥ 1`. -/
theorem theorem_4a (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < pth γ ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : ℕ, 1 ≤ J →
      Real.pi / J * (8 * (m n) * (n + m n) * p *
        Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (24 * (m n) / ϵ n))) ≤ 3 * ϵ n →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
        ∃ P : ODProtocol (Bits n × Bits (m n)) A
          (2 * J * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
            Real.log (24 * (m n) / ϵ n))),
          P.Distills (fun f => twoSidedFrac f (Real.pi / J) (p / (2 * J)))
            (fun f => boolOracle f) Set.univ (ϵ n) := by sorry

end OracleDistill
