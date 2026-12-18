-- Prove2me | Theorems.hex_db.hex_56.Thm_OracleDistill_theorem_2b
-- name    : OracleDistill.theorem_2b
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:31.335418+00:00
-- url     : https://prove2.me/theorems/db5601c4-cc84-56c6-ac9c-8e92300a3d51
-- title:
--   Theorem 2b — lower bound Ω(Mr/(N max_z lz)) for label-independent KL matrices
-- statement:
--   (Query complexity lower bound for distilling arbitrary families of Boolean oracles; arXiv:2609.31596v1, Theorem 2b, p. 17). Any OD protocol that distills `O_{F₀}` with `|F₀| ≥ 2` into itself with precision `ϵ ≤ 1/2`, and whose pre-query subspaces satisfy the KLC (38) for all `Z` errors of weight at most `r` with a label-independent KL matrix `C_t` for each query round `t`, has query complexity `T_OD = Ω(M_r/(N max_z l_z))` (41) for every choice of the weights `μ`, with `l_z` of Eq. (40). Encoding: one universal constant `c > 0` before `n, m, r, F₀, μ, ϵ` and the protocol (purified ancilla).
--
--   Differences from the source:
--   - encoding: Ω(M_r/(N max_z l_z)) for every μ; |F₀| ≥ 2; label-independent KL matrix C_t → ∃ c > 0 before n, m, r, F₀ (two distinct members), μ (IsPairWeights), ϵ ≤ 1/2 and every PureODProtocol with KLC r (P_{t,f}) (C t) for f ∈ F₀; reason: reading R1; purified ancilla as in Sec. V
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 2b, p. 17

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 2b** (Query complexity lower bound for distilling arbitrary families of Boolean oracles;
arXiv:2609.31596v1, Theorem 2b, p. 17). Any OD protocol that distills `O_{F₀}` with `|F₀| ≥ 2` into
itself with precision `ϵ ≤ 1/2`, and whose pre-query subspaces satisfy the KLC (38) for all `Z` errors
of weight at most `r` with a label-independent KL matrix `C_t` for each query round `t`, has query
complexity `T_OD = Ω(M_r/(N max_z l_z))` (41) for every choice of the weights `μ`, with `l_z` of
Eq. (40).
Encoding: one universal constant `c > 0` before `n, m, r, F₀, μ, ϵ` and the protocol (purified
ancilla). -/
theorem theorem_2b :
    ∃ c : ℝ, 0 < c ∧ ∀ (n m r : ℕ) (F0 : Set (Bits n → Bits m)), (∃ f ∈ F0, ∃ g ∈ F0, f ≠ g) →
      ∀ (μ : (Bits n → Bits m) × (Bits n → Bits m) → ℝ), IsPairWeights F0 μ →
      ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits m) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) F0 ϵ →
        (∃ C : ℕ → Matrix (Kr n r) (Kr n r) ℂ, ∀ t < T, ∀ f ∈ F0, KLC r (Q.preProj f t) (C t)) →
        c * ((Mr n r : ℝ) / ((2 : ℝ) ^ n * ⨆ z : Bits n, lz μ z)) ≤ T := by sorry

end OracleDistill
