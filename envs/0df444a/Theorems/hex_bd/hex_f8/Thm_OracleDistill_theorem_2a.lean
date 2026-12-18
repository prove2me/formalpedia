-- Prove2me | Theorems.hex_bd.hex_f8.Thm_OracleDistill_theorem_2a
-- name    : OracleDistill.theorem_2a
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:47.118476+00:00
-- url     : https://prove2.me/theorems/bdf832d1-41c0-5cbe-aeed-2579ad2bd3dd
-- title:
--   Theorem 2a — lower bound T_OD = Ω(min{M_r, (M_r N)^{1/4}}) for distilling Grover oracles under the KLC
-- statement:
--   (Query complexity lower bound for distilling Grover oracles; arXiv:2609.31596v1, Theorem 2a, p. 16). Any OD protocol that distills `O_{F_G}` into itself with precision `ϵ ≤ 1/2`, and whose pre-query subspaces satisfy the KLC (38) for all `Z` errors of weight at most `r`, has query complexity `T_OD = Ω(min{M_r, (M_r N)^{1/4}})` (39). Encoding: `Ω` is one universal constant `c > 0` quantified before `n ≥ 1`, `r`, `ϵ` and the protocol; the KL matrices `C_{t,f}` may depend on the round and the label; the protocol is written with its ancilla purified to `|A⟩` (Sec. V); Grover oracles have one response qubit.
--
--   Differences from the source:
--   - encoding: Ω(min{M_r, (M_r N)^{1/4}}); any OD protocol (ancilla purified for the KLC); Grover oracles → ∃ c > 0 before n ≥ 1, r, ϵ ≤ 1/2 and every PureODProtocol on Bits n × Bits 1 distilling O_{F_G} with the KLC for every pre-query subspace (KL matrices C t f); reason: reading R1; the class of Sec. V is defined on the purified protocol (a mixed ancilla is purified by enlarging A); Grover oracles have one response qubit
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 2a, p. 16

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 2a** (Query complexity lower bound for distilling Grover oracles; arXiv:2609.31596v1,
Theorem 2a, p. 16). Any OD protocol that distills `O_{F_G}` into itself with precision `ϵ ≤ 1/2`, and
whose pre-query subspaces satisfy the KLC (38) for all `Z` errors of weight at most `r`, has query
complexity `T_OD = Ω(min{M_r, (M_r N)^{1/4}})` (39).
Encoding: `Ω` is one universal constant `c > 0` quantified before `n ≥ 1`, `r`, `ϵ` and the
protocol; the KL matrices `C_{t,f}` may depend on the round and the label; the protocol is written
with its ancilla purified to `|A⟩` (Sec. V); Grover oracles have one response qubit. -/
theorem theorem_2a :
    ∃ c : ℝ, 0 < c ∧ ∀ (n r : ℕ), 1 ≤ n → ∀ (ϵ : ℝ), ϵ ≤ 1 / 2 →
      ∀ {A : Type} [Fintype A] [DecidableEq A] (T : ℕ) (Q : PureODProtocol (Bits n × Bits 1) A T),
        Q.Distills (fun f => boolOracle f) (fun f => boolOracle f) (groverSet n) ϵ →
        (∃ C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ,
          ∀ t < T, ∀ f ∈ groverSet n, KLC r (Q.preProj f t) (C t f)) →
        c * min (Mr n r : ℝ) (((Mr n r : ℝ) * 2 ^ n) ^ ((1 : ℝ) / 4)) ≤ T := by sorry

end OracleDistill
