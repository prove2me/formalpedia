-- Prove2me | Theorems.hex_49.hex_13.Thm_OracleDistill_theorem_1a
-- name    : OracleDistill.theorem_1a
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:57:43.996795+00:00
-- url     : https://prove2.me/theorems/49131ce4-0453-561d-ab3f-06e1f6a4449b
-- title:
--   Theorem 1a — distillation of Boolean oracles under adversarial noise with T_OD = 2⌈(2/η) ln(4/ϵ)⌉
-- statement:
--   (Distillation of Boolean oracles under adversarial noise; arXiv:2609.31596v1, Theorem 1a, p. 8). The two-stage protocol distills the family of weight-`w_P` noisy Boolean oracles `Õ^adv_F` into the family of ideal Boolean oracles `O_F` with precision `ϵ` and query complexity `T_OD = 2⌈(2/η) ln(4/ϵ)⌉` (13), provided the query states are generated from a seed state by Eq. (19) and satisfy the error orthogonality conditions (15) for `r ≥ 2w_P` errors with matched query power `η`. The protocol: stage 1 on the index register around each raw query, stage 2 with `L = ⌈(2/η)ln(4/ϵ)⌉` query blocks (`T_OD = 2L` raw queries), threshold `w* = 1`, and any recovery channel `Rec_I` satisfying the recovery identity (B22); the noise channels `E_f` are arbitrary weight-`w_P` noise channels on the index register, possibly depending on `f`.
--
--   Differences from the source:
--   - encoding: "the two-stage protocol … with query complexity T_OD = 2⌈(2/η)ln(4/ϵ)⌉" → twoStageAdv Θ_s L 1 Rec, built from 2L raw calls with L = ⌈(2/η)ln(4/ϵ)⌉, for every recovery channel Rec satisfying (B22); reason: the channel-level description of Sec. B 2 (Eq. (B24)); "any recovery satisfying (B22)" as in the protocol (PDF 37)
--   - encoding: the family Õ^adv_F of weight-w_P noisy oracles (noise possibly label dependent) → every assignment f ↦ E_f of weight-w_P noise channels on the index register, Õ_f = (E_f ⊗ I) ∘ O_f; reason: definition (B2)
--   - encoding: n, m ≥ 1, η the matched query power, ϵ the precision → 1 ≤ n, 1 ≤ m, 0 < η, 0 < ϵ; reason: standing assumptions (PDF 7); L contains 1/η
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Theorem 1a, p. 8

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Theorem 1a** (Distillation of Boolean oracles under adversarial noise; arXiv:2609.31596v1,
Theorem 1a, p. 8). The two-stage protocol distills the family of weight-`w_P` noisy Boolean oracles
`Õ^adv_F` into the family of ideal Boolean oracles `O_F` with precision `ϵ` and query complexity
`T_OD = 2⌈(2/η) ln(4/ϵ)⌉` (13), provided the query states are generated from a seed state by Eq. (19)
and satisfy the error orthogonality conditions (15) for `r ≥ 2w_P` errors with matched query power
`η`.
The protocol: stage 1 on the index register around each raw query, stage 2 with `L = ⌈(2/η)ln(4/ϵ)⌉`
query blocks (`T_OD = 2L` raw queries), threshold `w* = 1`, and any recovery channel `Rec_I`
satisfying the recovery identity (B22); the noise channels `E_f` are arbitrary weight-`w_P` noise
channels on the index register, possibly depending on `f`. -/
theorem theorem_1a (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (wP r : ℕ) (hr : 2 * wP ≤ r)
    (Θs : Bits n → ℂ) (hEOC : EOC Θs r) (hη : 0 < matchedPower Θs) (ϵ : ℝ) (hϵ : 0 < ϵ)
    (Rec : Superop (QI n (Nat.ceil (2 / matchedPower Θs * Real.log (4 / ϵ))) × Bits n) (Bits n))
    (hRec : IsChannel Rec)
    (hRecId : RecoveryIdentity Θs (Nat.ceil (2 / matchedPower Θs * Real.log (4 / ϵ))) r Rec)
    (E : (Bits n → Bits m) → Superop (Bits n) (Bits n)) (hE : ∀ f, IsWeightNoise wP (E f))
    (f : Bits n → Bits m) :
    dnorm (twoStageAdv Θs (Nat.ceil (2 / matchedPower Θs * Real.log (4 / ϵ))) 1 Rec
      (idxNoisyOracle (E f) f) - boolOracle f) ≤ ϵ := by sorry

end OracleDistill
