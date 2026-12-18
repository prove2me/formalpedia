-- Prove2me | Theorems.hex_ae.hex_ac.Thm_OracleDistill_corollary_19_1
-- name    : OracleDistill.corollary_19_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:13.204481+00:00
-- url     : https://prove2.me/theorems/aeac7ee2-f5b6-5c06-ba8e-35ee39ac80d6
-- title:
--   Corollary 19.1 — i.i.d. distillation via Construction 3 below p^(3)_th
-- statement:
--   (Distillation under i.i.d. depolarizing noise via Construction 3; arXiv:2609.31596v1, Corollary 19.1, p. 57). For constants `0 < α ≤ 0.16`, `α < α_seq ≤ 1/2 − α`, any precision `ϵ(n) ∈ (0,1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant `p < p^(3)_th(α, α_seq, ν)` and all sufficiently large `n`, the two-stage protocol with the query states of Construction 3, the sequential recovery with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills `Õ^iid_F` into `O_F` with precision `ϵ` and query complexity `T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²)(1/ξ(n)) N^{H(α)+2α} ln(12m/ϵ)⌉` (C44), `p_t = 2p/3`, where `ξ(n) ≥ 1`, `log ξ(n) = o(n)` is the free function of Construction 3. The threshold `p^(3)_th(α, α_seq, ν)` is the unique solution of `min{6α + α² + H(2α) + E₀, D(α_seq‖p_eff)} = H(α) + 2α + ν` with `p_eff < α_seq` (C45). Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`; every admissible test order.
--
--   Differences from the source:
--   - reading: "the query states of Construction 3" → the explicit Construction 3 seed c3Seed n α ξ (Eqs. (E6), (E26)); reason: reading R7 of the brief
--   - encoding: finite decay rate ν; p a constant error rate; T_OD = (C44) → a real ν with decayRate ϵ = ν; 0 ≤ p; the protocol iidDistilled for every admissible order and 2·Liid = (C44); reason: L of (C34) at η = ξ(n)2^{−n(H(α)+2α)} gives exactly (C44)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 19.1, p. 57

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

/-- **Corollary 19.1** (Distillation under i.i.d. depolarizing noise via Construction 3;
arXiv:2609.31596v1, Corollary 19.1, p. 57). For constants `0 < α ≤ 0.16`, `α < α_seq ≤ 1/2 − α`, any
precision `ϵ(n) ∈ (0,1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant
`p < p^(3)_th(α, α_seq, ν)` and all sufficiently large `n`, the two-stage protocol with the query
states of Construction 3, the sequential recovery with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills
`Õ^iid_F` into `O_F` with precision `ϵ` and query complexity
`T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²)(1/ξ(n)) N^{H(α)+2α} ln(12m/ϵ)⌉` (C44), `p_t = 2p/3`, where
`ξ(n) ≥ 1`, `log ξ(n) = o(n)` is the free function of Construction 3. The threshold
`p^(3)_th(α, α_seq, ν)` is the unique solution of
`min{6α + α² + H(2α) + E₀, D(α_seq‖p_eff)} = H(α) + 2α + ν` with `p_eff < α_seq` (C45).
Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`; every admissible test order. -/
theorem corollary_19_1 (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 4 / 25) (hαs0 : α < αseq)
    (hαs1 : αseq ≤ 1 / 2 - α) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ)
    (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (ξ : ℕ → ℝ) (hξ : AdmissibleXi ξ) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p3th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c3Seed n α ξ) ord p (ϵ n) (iidDepolOracle p f) - boolOracle f)
            ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c3Seed n α ξ)) (m n) (ϵ n) =
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 * (1 / ξ n) *
          (2 : ℝ) ^ ((n : ℝ) * (H2 α + 2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧
      ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν (p3th α αseq ν) := by sorry

end OracleDistill
