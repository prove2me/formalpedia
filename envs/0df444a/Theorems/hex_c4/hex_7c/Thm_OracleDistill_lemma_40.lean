-- Prove2me | Theorems.hex_c4.hex_7c.Thm_OracleDistill_lemma_40
-- name    : OracleDistill.lemma_40
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:34.383662+00:00
-- url     : https://prove2.me/theorems/c47c49bb-dd88-554b-9a7a-c782c982858b
-- title:
--   Lemma 40 — per-query change of the Grover-averaged pair-test progress
-- statement:
--   (Bound on change in average progress; arXiv:2609.31596v1, Lemma 40, p. 84). For any `1 ≤ t ≤ T_OD`, the change in the average progress of the Grover pair tests caused by the `t`-th query satisfies `|W̄(t+1) − W̄(t)| ≤ 4√(D_t/(M_r(N − 1)))`, `D_t = ∑_x Λ_{C_{t,f_x}}(x)` (F26). Setting (Sec. F 2): a protocol on Grover oracles (`m = 1`) with purified ancilla whose pre-query subspaces `P_{t,f_x}` satisfy the KLC for `r` errors with KL matrices `C_{t,f_x}`; `n ≥ 1`. Indexing: the paper's query `t` is `t + 1` here (`t = 0, …, T−1`), `W̄(t)` is `avgProgress t`.
--
--   Differences from the source:
--   - encoding: 1 ≤ t ≤ T_OD; W̄(t); D_t with C_{t,f_x} → t < T (0-based); avgProgress t is the paper's W̄(t+1); KL matrices C t f supplied with the KLC of every pre-query subspace; n ≥ 1; reason: index shift; N − 1 > 0 needs n ≥ 1 (Grover family with ≥ 2 members)
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 40, p. 84

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 40** (Bound on change in average progress; arXiv:2609.31596v1, Lemma 40, p. 84). For any
`1 ≤ t ≤ T_OD`, the change in the average progress of the Grover pair tests caused by the `t`-th
query satisfies `|W̄(t+1) − W̄(t)| ≤ 4√(D_t/(M_r(N − 1)))`, `D_t = ∑_x Λ_{C_{t,f_x}}(x)` (F26).
Setting (Sec. F 2): a protocol on Grover oracles (`m = 1`) with purified ancilla whose pre-query
subspaces `P_{t,f_x}` satisfy the KLC for `r` errors with KL matrices `C_{t,f_x}`; `n ≥ 1`.
Indexing: the paper's query `t` is `t + 1` here (`t = 0, …, T−1`), `W̄(t)` is `avgProgress t`. -/
theorem lemma_40 {n T : ℕ} (hn : 1 ≤ n) {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits 1) A T) (r : ℕ)
    (C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)))
    (t : ℕ) (ht : t < T) :
    |Q.avgProgress (t + 1) - Q.avgProgress t| ≤
      4 * Real.sqrt ((∑ x : Bits n, christoffel (C t (groverFun x)) x) /
        ((Mr n r : ℝ) * ((2 : ℝ) ^ n - 1))) := by sorry

end OracleDistill
