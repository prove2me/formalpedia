-- Prove2me | Theorems.hex_7b.hex_b5.Thm_OracleDistill_corollary_2b_2
-- name    : OracleDistill.corollary_2b_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:56.629498+00:00
-- url     : https://prove2.me/theorems/7bb5dfe8-29bb-5f0f-ac8b-6c2ac229b743
-- title:
--   Corollary 2b.2 — fixed-period Simon family: T_OD = Ω(Mr)
-- statement:
--   (Lower bound for distilling fixed-period Simon oracles with label-independent KL matrices; arXiv:2609.31596v1, Corollary 2b.2, p. 89). For any nonzero `s ∈ {0,1}^n`, let `F^Sim_s` be the set of functions `f : {0,1}^n → {0,1}^n` with `f(x) = f(y)` iff `x ⊕ y ∈ {0^n, s}`. Any OD protocol as in Theorem 2b that distills `O_{F^Sim_s}` into itself, with oracles carrying `m = n` response qubits, has query complexity `T_OD = Ω(M_r)`. (One universal constant; purified ancilla.)
--
--   Differences from the source:
--   - encoding: Ω(M_r) → ∃ c > 0 before n, s ≠ 0, r, ϵ ≤ 1/2 and the protocol (m = n); reason: reading R1
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Corollary 2b.2, p. 89

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Corollary 2b.2** (Lower bound for distilling fixed-period Simon oracles with label-independent
KL matrices; arXiv:2609.31596v1, Corollary 2b.2, p. 89). For any nonzero `s ∈ {0,1}^n`, let
`F^Sim_s` be the set of functions `f : {0,1}^n → {0,1}^n` with `f(x) = f(y)` iff `x ⊕ y ∈ {0^n, s}`.
Any OD protocol as in Theorem 2b that distills `O_{F^Sim_s}` into itself, with oracles carrying
`m = n` response qubits, has query complexity `T_OD = Ω(M_r)`.
(One universal constant; purified ancilla.) -/
theorem corollary_2b_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ) (s : Bits n), s ≠ zeroB n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits n) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (simonSet n s) ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ simonSet n s, KLC r (Q.preProj f t) (C t)) →
        c * (Mr n r : ℝ) ≤ T := by sorry

end OracleDistill
