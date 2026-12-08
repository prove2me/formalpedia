-- Prove2me | Theorems.hex_c5.hex_01.Thm_OracleDistill_theorem_4b
-- name    : OracleDistill.theorem_4b
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:47.263343+00:00
-- url     : https://prove2.me/theorems/c501daaf-4bfc-57fa-b026-bb5083a810f5
-- title:
--   Theorem 4b — distillation of continuous-time oracles e^{θL_f} with total evolution time 2πL
-- statement:
--   (Distillation of continuous-time Boolean oracles under i.i.d. depolarizing noise; arXiv:2609.31596v1, Theorem 4b, p. 102). For any constant `γ ∈ (0, 1)`, any precision `ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant noise rate `Γ > 0` with `Γ < (3/(4π)) ln(3/(3 − 4p_th(γ, ν)))` (H28), any angle `θ = π/J ≤ θ_th` with integer `J` and `θ_th = 3ϵ/(8πm(n+m)ΓL)`, `L = ⌈16(2 + e^{−4πΓ/3}) e^{8πΓ/3} N^γ ln(24m/ϵ)⌉` (H29), and all sufficiently large `n`, there exists a protocol that distills the family of continuous-time i.i.d.-depolarizing oracles `Õ^ct_F(θ) = {e^{θL_f}}` into `O_F` with precision `ϵ` and total evolution time `θT^ct_OD = 2πL` (H30), i.e. `T^ct_OD = 2πL/θ = 2JL`. Encoding: the protocol is an OD protocol of Eq. (9); `ν` real, `m(n) ≥ 1`.
--
--   Differences from the source:
--   - encoding: "there exists a protocol … total evolution time 2πL" → ∃ an OD protocol of Eq. (9) with T = 2JL queries to e^{θL_f}, θ = π/J; reason: definition of an OD protocol (Sec. III); a real ν with decayRate ϵ = ν, m(n) ≥ 1
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 4b, p. 102

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 4b** (Distillation of continuous-time Boolean oracles under i.i.d. depolarizing noise;
arXiv:2609.31596v1, Theorem 4b, p. 102). For any constant `γ ∈ (0, 1)`, any precision
`ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant noise rate
`Γ > 0` with `Γ < (3/(4π)) ln(3/(3 − 4p_th(γ, ν)))` (H28), any angle `θ = π/J ≤ θ_th` with integer
`J` and `θ_th = 3ϵ/(8πm(n+m)ΓL)`, `L = ⌈16(2 + e^{−4πΓ/3}) e^{8πΓ/3} N^γ ln(24m/ϵ)⌉` (H29), and all
sufficiently large `n`, there exists a protocol that distills the family of continuous-time
i.i.d.-depolarizing oracles `Õ^ct_F(θ) = {e^{θL_f}}` into `O_F` with precision `ϵ` and total
evolution time `θT^ct_OD = 2πL` (H30), i.e. `T^ct_OD = 2πL/θ = 2JL`.
Encoding: the protocol is an OD protocol of Eq. (9); `ν` real, `m(n) ≥ 1`. -/
theorem theorem_4b (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (Γ : ℝ) (hΓ0 : 0 < Γ) (hΓ : Γ < 3 / (4 * Real.pi) * Real.log (3 / (3 - 4 * pth γ ν))) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ J : ℕ, 1 ≤ J →
      Real.pi / J ≤ 3 * ϵ n / (8 * Real.pi * (m n) * (n + m n) * Γ *
        Nat.ceil (16 * (2 + Real.exp (-(4 * Real.pi * Γ / 3))) * Real.exp (8 * Real.pi * Γ / 3) *
          (2 : ℝ) ^ ((n : ℝ) * γ) * Real.log (24 * (m n) / ϵ n))) →
      ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A),
        ∃ P : ODProtocol (Bits n × Bits (m n)) A
          (2 * J * Nat.ceil (16 * (2 + Real.exp (-(4 * Real.pi * Γ / 3))) *
            Real.exp (8 * Real.pi * Γ / 3) * (2 : ℝ) ^ ((n : ℝ) * γ) * Real.log (24 * (m n) / ϵ n))),
          P.Distills (fun f => ctOracle f Γ (Real.pi / J)) (fun f => boolOracle f) Set.univ
            (ϵ n) := by sorry

end OracleDistill
