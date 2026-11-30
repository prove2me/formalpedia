-- Prove2me | Theorems.hex_c8.hex_68.Thm_PeterfalviProblem_exists_masterFormula_of_no_collision
-- name    : PeterfalviProblem.exists_masterFormula_of_no_collision
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:41:27.424877+00:00
-- url     : https://prove2.me/theorems/c8687a7a-687b-500d-a21f-1ccaa5d54126
-- title:
--   Peterfalvi Problem: exists master Formula of no collision
-- statement:
--   **Without collisions, the master formula holds**, given three distinct Paley points. If
--   some edge has a square ratio, we use it as the anchor. Otherwise, if some edge has a ratio other
--   than `-1`, then that ratio is not a square, and we use this edge. Otherwise every ratio is `-1`,
--   which is impossible by `false_of_three_antipodal`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L507-L555
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean#L507-L555

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.exists_masterFormula_of_no_collision (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ c₀ c₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hcc : normOneVal c₀ = normOneVal c₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀) (hac : normOneVal a₀ ≠ normOneVal c₀)
    (hbc : normOneVal b₀ ≠ normOneVal c₀)
    (hnocoll : ∀ p₀ p₁ r₀ r₁ : normOneUnits p q,
      normOneVal p₀ = normOneVal p₁ + 1 → normOneVal r₀ = normOneVal r₁ + 1 →
      normOneVal p₀ ≠ normOneVal r₀ →
      normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ normOneVal r₁ ^ e - normOneVal p₁ ^ e) :
    ∃ lamP lamM : GaloisField p q, MasterFormula e lamP lamM := by sorry
