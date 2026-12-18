-- Prove2me | Theorems.hex_8a.hex_57.Thm_OracleDistill_lemma_41
-- name    : OracleDistill.lemma_41
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:32.052481+00:00
-- url     : https://prove2.me/theorems/8a575023-f8af-5e0e-bd94-7021fd09531c
-- title:
--   Lemma 41 — Dt ≤ min{N, (√(N/Mr)+2(t−1))²}
-- statement:
--   (Slow growth of `D_t`; arXiv:2609.31596v1, Lemma 41, p. 85). For any `1 ≤ t ≤ T_OD`, `D_t ≤ min{N, (√(N/M_r) + 2(t − 1))²}` (F32). Same setting and indexing as Lemma 40 (`t − 1` of the paper is `t` here).
--
--   Differences from the source:
--   - encoding: 1 ≤ t ≤ T_OD, (√(N/M_r) + 2(t − 1))² → t < T (0-based), (√(N/M_r) + 2t)²; reason: index shift
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 41, p. 85

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 41** (Slow growth of `D_t`; arXiv:2609.31596v1, Lemma 41, p. 85). For any `1 ≤ t ≤ T_OD`,
`D_t ≤ min{N, (√(N/M_r) + 2(t − 1))²}` (F32).
Same setting and indexing as Lemma 40 (`t − 1` of the paper is `t` here). -/
theorem lemma_41 {n T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits 1) A T) (r : ℕ)
    (C : ℕ → (Bits n → Bits 1) → Matrix (Kr n r) (Kr n r) ℂ)
    (hKLC : ∀ t < T, ∀ x : Bits n, KLC r (Q.preProj (groverFun x) t) (C t (groverFun x)))
    (t : ℕ) (ht : t < T) :
    ∑ x : Bits n, christoffel (C t (groverFun x)) x ≤
      min ((2 : ℝ) ^ n) ((Real.sqrt ((2 : ℝ) ^ n / Mr n r) + 2 * t) ^ 2) := by sorry

end OracleDistill
