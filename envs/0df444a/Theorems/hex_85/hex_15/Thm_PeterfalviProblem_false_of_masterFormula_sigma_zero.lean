-- Prove2me | Theorems.hex_85.hex_15.Thm_PeterfalviProblem_false_of_masterFormula_sigma_zero
-- name    : PeterfalviProblem.false_of_masterFormula_sigma_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:42:04.040609+00:00
-- url     : https://prove2.me/theorems/85156f9b-4a2b-5bbb-bb3f-d0ecf326e8de
-- title:
--   Peterfalvi Problem: false of master Formula sigma zero
-- statement:
--   **The branch `λ₊ + λ₋ = 0`.** Then the master formula for the pairs `(p, r)` and `(r, p)`
--   gives `K(p) = K(r)`. So `K` is constant on the Paley points. Since
--   `K(p) = -powDiff (e²) p₁`, two distinct Paley points give a collision of `powDiff (e²)`, and hence
--   a collision of `powDiff e` (`Paley.exists_paley_collision_pow_mul_down`). This contradicts
--   `false_of_collisionPair`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L104-L195
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L104-L195

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_masterFormula_sigma_zero (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hq3 : q ≠ 3) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {a₀ a₁ b₀ b₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀)
    {lam : GaloisField p q} (hmaster : MasterFormula e lam (-lam)) : False := by sorry
