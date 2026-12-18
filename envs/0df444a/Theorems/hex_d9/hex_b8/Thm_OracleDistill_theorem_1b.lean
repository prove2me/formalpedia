-- Prove2me | Theorems.hex_d9.hex_b8.Thm_OracleDistill_theorem_1b
-- name    : OracleDistill.theorem_1b
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:54.138761+00:00
-- url     : https://prove2.me/theorems/d9b876e6-b40e-5b7b-980e-b3b072eb845a
-- title:
--   Theorem 1b — distillation of Boolean oracles under i.i.d. depolarizing noise below p_th(γ, ν)
-- statement:
--   (Distillation of Boolean oracles under i.i.d. depolarizing noise; arXiv:2609.31596v1, Theorem 1b, p. 13). For any constant overhead exponent `γ ∈ (0, 1)`, any precision `ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν = limsup (1/n) log₂(1/ϵ)`, any number `m` of response qubits with `log₂ m = o(n)`, and any constant per-qubit error rate `p < p_th(γ, ν)`, the two-stage protocol, with its parameters set from `p`, distills `Õ^iid_F` into `O_F` with precision `ϵ` for all sufficiently large `n`, with query complexity at most `T_OD = 2⌈(48(9 − 4p)/(3 − 4p)²) N^γ ln(12m/ϵ)⌉` (33). The threshold is positive for every such `γ` and `ν` and equals `p_th(γ, ν)` of Eq. (34). The protocol (proof, PDF 59): Construction 3 at `α^(3)` with `ξ = 1` and `r_seq = ⌊(1/2 − α^(3))n⌋`, or Construction 2 at `α^(2)` with `r_seq = n`; sequential recovery (any admissible order), `L = ⌈L₀⌉` of (C34), `w* = ηL/2`, `T_OD = 2L`. Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`.
--
--   Differences from the source:
--   - reading: "the two-stage protocol, with its parameters set from p" → a disjunction of the two configurations of the proof (PDF 59): Construction 3 at α^(3), ξ = 1, r_seq = ⌊(1/2 − α^(3))n⌋, or Construction 2 at α^(2), r_seq = n; both with L = ⌈L₀⌉ of (C34), w* = ηL/2 and every admissible order; reason: the proof uses whichever corollary applies at p; each disjunct holds for all n ≥ n₀
--   - encoding: finite decay rate ν; constant error rate p; m response qubits → a real ν with decayRate ϵ = ν; 0 ≤ p; m(n) ≥ 1; reason: same instances (reading R2 includes p = 0)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 1b, p. 13

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_2e.hex_3e.Def_OracleDistill_Constructions
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 1b** (Distillation of Boolean oracles under i.i.d. depolarizing noise;
arXiv:2609.31596v1, Theorem 1b, p. 13). For any constant overhead exponent `γ ∈ (0, 1)`, any
precision `ϵ = ϵ(n) ∈ (0, 1)` with finite decay rate `ν = limsup (1/n) log₂(1/ϵ)`, any number `m` of
response qubits with `log₂ m = o(n)`, and any constant per-qubit error rate `p < p_th(γ, ν)`, the
two-stage protocol, with its parameters set from `p`, distills `Õ^iid_F` into `O_F` with precision
`ϵ` for all sufficiently large `n`, with query complexity at most
`T_OD = 2⌈(48(9 − 4p)/(3 − 4p)²) N^γ ln(12m/ϵ)⌉` (33). The threshold is positive for every such `γ`
and `ν` and equals `p_th(γ, ν)` of Eq. (34).
The protocol (proof, PDF 59): Construction 3 at `α^(3)` with `ξ = 1` and `r_seq = ⌊(1/2 − α^(3))n⌋`,
or Construction 2 at `α^(2)` with `r_seq = n`; sequential recovery (any admissible order),
`L = ⌈L₀⌉` of (C34), `w* = ηL/2`, `T_OD = 2L`. Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`. -/
theorem theorem_1b (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < pth γ ν) :
    0 < pth γ ν ∧
    ((∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n (Nat.floor ((1 / 2 - alpha3 γ) * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n (alpha3 γ) (fun _ => 1)) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n (alpha3 γ) (fun _ => 1))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n))) ∨
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ ord : List (Bits n), AdmissibleOrder n n ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (alpha2 γ * n))) ord p (ϵ n)
            (iidDepolOracle p f) - boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (alpha2 γ * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (48 * (9 - 4 * p) / (3 - 4 * p) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * γ) *
          Real.log (12 * (m n) / ϵ n)))) := by sorry

end OracleDistill
