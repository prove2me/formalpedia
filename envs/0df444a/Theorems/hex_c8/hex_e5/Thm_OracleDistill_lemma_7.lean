-- Prove2me | Theorems.hex_c8.hex_e5.Thm_OracleDistill_lemma_7
-- name    : OracleDistill.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:37:00.01357+00:00
-- url     : https://prove2.me/theorems/c8e51648-59d2-58cc-9d8d-ca0f6e73e8a8
-- title:
--   Lemma 7 — monotonicity, limits and level sets of b ↦ D(a‖b)
-- statement:
--   (Monotonicity of the binary relative entropy; arXiv:2609.31596v1, Lemma 7, p. 32). For any `a ∈ (0, 1]`: (i) `D(a‖b)` is continuous and strictly decreasing in `b` on `(0, a]`, (ii) `D(a‖a) = 0` and `D(a‖b) → ∞` as `b → 0+`, (iii) for every `t > 0` there is a unique `b* ∈ (0, a)` with `D(a‖b*) = t`, (iv) for this `b*`, a given `b ∈ (0, a)` satisfies `D(a‖b) > t` if and only if `b < b*`. (`D` in bits with values in `[0, +∞]`, `0 log 0 = 0`.)
--
--   Differences from the source:
--   - encoding: D(a‖b) → ∞ and continuity of D(a‖·) → D takes values in EReal ([0, +∞]); continuity and the limit are in the order topology of EReal; reason: D(a‖0) = +∞ needs an extended value; on (0, a] the values are finite and the topology agrees with ℝ
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 7, p. 32

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 7** (Monotonicity of the binary relative entropy; arXiv:2609.31596v1, Lemma 7, p. 32).
For any `a ∈ (0, 1]`: (i) `D(a‖b)` is continuous and strictly decreasing in `b` on `(0, a]`,
(ii) `D(a‖a) = 0` and `D(a‖b) → ∞` as `b → 0+`, (iii) for every `t > 0` there is a unique
`b* ∈ (0, a)` with `D(a‖b*) = t`, (iv) for this `b*`, a given `b ∈ (0, a)` satisfies `D(a‖b) > t`
if and only if `b < b*`. (`D` in bits with values in `[0, +∞]`, `0 log 0 = 0`.) -/
theorem lemma_7 (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (ContinuousOn (fun b => klB a b) (Set.Ioc 0 a) ∧
      StrictAntiOn (fun b => klB a b) (Set.Ioc 0 a)) ∧
    (klB a a = 0 ∧ Tendsto (fun b => klB a b) (𝓝[>] 0) (𝓝 ⊤)) ∧
    (∀ t : ℝ, 0 < t → ∃! b : ℝ, b ∈ Set.Ioo 0 a ∧ klB a b = (t : EReal)) ∧
    (∀ t : ℝ, 0 < t → ∀ bs ∈ Set.Ioo 0 a, klB a bs = (t : EReal) →
      ∀ b ∈ Set.Ioo 0 a, ((t : EReal) < klB a b ↔ b < bs)) := by sorry

end OracleDistill
