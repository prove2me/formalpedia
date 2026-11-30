-- Prove2me | Theorems.hex_69.hex_f0.Thm_PeterfalviProblem_false_of_antipodal_edge
-- name    : PeterfalviProblem.false_of_antipodal_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:04.840341+00:00
-- url     : https://prove2.me/theorems/69f0e486-8e96-5d57-9879-488db121d4b8
-- title:
--   Peterfalvi Problem: false of antipodal edge
-- statement:
--   An edge with `δ₁ = -δ₀` and `K(p) + K(r) ≠ 0` gives a contradiction.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L377-L398
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L377-L398

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_antipodal_edge (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {p₀ p₁ r₀ r₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (hrr : normOneVal r₀ = normOneVal r₁ + 1)
    (hne : normOneVal p₀ ≠ normOneVal r₀)
    (hopp : normOneVal r₁ ^ e - normOneVal p₁ ^ e
      = -(normOneVal r₀ ^ e - normOneVal p₀ ^ e))
    (hK : (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e))
      + (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) ≠ 0) : False := by sorry
