-- Prove2me | Theorems.hex_65.hex_14.Thm_PeterfalviProblem_false_of_three_antipodal
-- name    : PeterfalviProblem.false_of_three_antipodal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:41:04.249831+00:00
-- url     : https://prove2.me/theorems/6514564b-ae7f-56c7-9a21-b3083701d0dd
-- title:
--   Peterfalvi Problem: false of three antipodal
-- statement:
--   Three distinct Paley points cannot have all three ratios `δ₁ / δ₀` equal to `-1`. Otherwise
--   `K(a) + K(b) = K(a) + K(c) = K(b) + K(c) = 0` by `weight_sum_eq_zero_of_antipodal_edge`. So
--   `2 K(c) = 0`, and hence `K(c) = 0`, because `2 ≠ 0` in characteristic three. But `K(c) ≠ 0`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L38-L69
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L38-L69

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_three_antipodal (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ c₀ c₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hcc : normOneVal c₀ = normOneVal c₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀) (hac : normOneVal a₀ ≠ normOneVal c₀)
    (hbc : normOneVal b₀ ≠ normOneVal c₀)
    (hoppab : normOneVal b₁ ^ e - normOneVal a₁ ^ e
      = -(normOneVal b₀ ^ e - normOneVal a₀ ^ e))
    (hoppac : normOneVal c₁ ^ e - normOneVal a₁ ^ e
      = -(normOneVal c₀ ^ e - normOneVal a₀ ^ e))
    (hoppbc : normOneVal c₁ ^ e - normOneVal b₁ ^ e
      = -(normOneVal c₀ ^ e - normOneVal b₀ ^ e)) : False := by sorry
