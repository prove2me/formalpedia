-- Prove2me | Theorems.hex_8b.hex_75.Thm_OracleDistill_corollary_19_2
-- name    : OracleDistill.corollary_19_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:59.479563+00:00
-- url     : https://prove2.me/theorems/8b751e5d-e0f6-5788-bcf4-f3be430ce814
-- title:
--   Corollary 19.2 — i.i.d. distillation via Construction 2 below p^(2)_th
-- statement:
--   (Distillation under i.i.d. depolarizing noise via Construction 2; arXiv:2609.31596v1, Corollary 19.2, p. 58). For constants `0 < α ≤ 1/4` and either `α < α_seq ≤ 1/2`, or `α_seq = 1` and `α < 1/4`, any precision `ϵ(n) ∈ (0,1)` with finite decay rate `ν`, any `m` with `log₂ m = o(n)`, any constant `p < p^(2)_th(α, α_seq, ν)` and all sufficiently large `n`, the two-stage protocol with the query states of Construction 2, the sequential recovery with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills `Õ^iid_F` into `O_F` with precision `ϵ` and query complexity `T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²) N^{H(2α)} ln(12m/ϵ)⌉` (C47). The threshold `p^(2)_th(α, α_seq, ν)` is the unique solution of `min{2H(2α) + E₀, D(α_seq‖p_eff)} = H(2α) + ν` with `p_eff < α_seq` (C48). Reading: the query complexity `2L` of the protocol is at most (C47). Encoded: `p ≥ 0`, `ν` real, `m(n) ≥ 1`; every admissible test order.
--
--   Differences from the source:
--   - reading: query complexity T_OD = (C47) → 2L ≤ (C47) for the protocol's L = ⌈L₀⌉ at η = M_{2r}^{−1}; reason: reading R4 of the brief: the proof substitutes η = M_{2r}^{−1} ≥ 2^{−nH(2α)}, so (C47) bounds 2⌈L₀⌉ (Theorem 1b's own wording is "at most")
--   - encoding: finite decay rate ν; p a constant error rate → a real ν with decayRate ϵ = ν; 0 ≤ p; every admissible order; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 19.2, p. 58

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

/-- **Corollary 19.2** (Distillation under i.i.d. depolarizing noise via Construction 2;
arXiv:2609.31596v1, Corollary 19.2, p. 58). For constants `0 < α ≤ 1/4` and either
`α < α_seq ≤ 1/2`, or `α_seq = 1` and `α < 1/4`, any precision `ϵ(n) ∈ (0,1)` with finite decay rate
`ν`, any `m` with `log₂ m = o(n)`, any constant `p < p^(2)_th(α, α_seq, ν)` and all sufficiently
large `n`, the two-stage protocol with the query states of Construction 2, the sequential recovery
with `r_seq = ⌊α_seq n⌋` and `L` of (C34) distills `Õ^iid_F` into `O_F` with precision `ϵ` and query
complexity `T_OD = 2⌈(16(3 − 2p_t)/(1 − 2p_t)²) N^{H(2α)} ln(12m/ϵ)⌉` (C47). The threshold
`p^(2)_th(α, α_seq, ν)` is the unique solution of `min{2H(2α) + E₀, D(α_seq‖p_eff)} = H(2α) + ν`
with `p_eff < α_seq` (C48).
Reading: the query complexity `2L` of the protocol is at most (C47). Encoded: `p ≥ 0`, `ν` real,
`m(n) ≥ 1`; every admissible test order. -/
theorem corollary_19_2 (α αseq : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4)
    (hαs : (α < αseq ∧ αseq ≤ 1 / 2) ∨ (αseq = 1 ∧ α < 1 / 4)) (ϵ : ℕ → ℝ)
    (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (ν : ℝ) (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ)
    (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m) (p : ℝ) (hp0 : 0 ≤ p) (hp : p < p2th α αseq ν) :
    (∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ (ord : List (Bits n)), AdmissibleOrder n (Nat.floor (αseq * n)) ord →
        ∀ f : Bits n → Bits (m n),
          dnorm (iidDistilled (c2Seed n (Nat.floor (α * n))) ord p (ϵ n) (iidDepolOracle p f) -
            boolOracle f) ≤ ϵ n) ∧
      2 * Liid p (matchedPower (c2Seed n (Nat.floor (α * n)))) (m n) (ϵ n) ≤
        2 * Nat.ceil (16 * (3 - 2 * (2 * p / 3)) / (1 - 2 * (2 * p / 3)) ^ 2 *
          (2 : ℝ) ^ ((n : ℝ) * H2 (2 * α)) * Real.log (12 * (m n) / ϵ n))) ∧
    (∃! q : ℝ, q ∈ Set.Ioo 0 (3 / 4) ∧ ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν q) ∧
    ThrSolves α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν (p2th α αseq ν) := by sorry

end OracleDistill
