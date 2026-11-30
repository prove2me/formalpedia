-- Prove2me | Theorems.hex_a8.hex_66.Thm_PeterfalviProblem_weight_sum_eq_zero_of_antipodal_edge
-- name    : PeterfalviProblem.weight_sum_eq_zero_of_antipodal_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:26.6848+00:00
-- url     : https://prove2.me/theorems/a8664ade-e6a2-5f96-9e09-3e7ccb80a89c
-- title:
--   Peterfalvi Problem: weight sum eq zero of antipodal edge
-- statement:
--   An edge with `δ₁ = -δ₀` has `K(p) + K(r) = 0`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L401-L413
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L401-L413

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.weight_sum_eq_zero_of_antipodal_edge (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hne : normOneVal p₀ ≠ normOneVal r₀)
    (hopp : normOneVal r₁ ^ e - normOneVal p₁ ^ e
      = -(normOneVal r₀ ^ e - normOneVal p₀ ^ e)) :
    (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      + (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) = 0 := by sorry
