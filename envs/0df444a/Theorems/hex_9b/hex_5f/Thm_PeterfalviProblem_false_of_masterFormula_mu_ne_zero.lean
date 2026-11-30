-- Prove2me | Theorems.hex_9b.hex_5f.Thm_PeterfalviProblem_false_of_masterFormula_mu_ne_zero
-- name    : PeterfalviProblem.false_of_masterFormula_mu_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:43:11.724421+00:00
-- url     : https://prove2.me/theorems/9b5f4539-23e4-460d-ab9e-56bb9f3b7836
-- title:
--   Peterfalvi Problem: false of master Formula mu ne zero
-- statement:
--   **The branch `λ₊ ∉ 𝔽₃` or `λ₋ ∉ 𝔽₃`.** Write `μ(x) = λ(x) - λ(x)³`. The master formula
--   for the pair `(p³, r³)`, compared with the cube of the master formula for `(p, r)`, gives
--   `μ(δ₀) δ₀^{3e} = μ(δ₁) δ₁^{3e}`. Adding the same identity for the pair `(r, p)` gives
--   `μ₋ = -μ₊`, since there is no collision. So `μ₊ ≠ 0`, and then every edge has `δ₁ = -δ₀`. The
--   master formula becomes `K(a) = (λ₊ + λ₋) δ₀ᵉ` for every edge from `a`. This determines the end
--   point of the edge, so `a` cannot have two different partners.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L242-L420
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean#L242-L420

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
import Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_masterFormula_mu_ne_zero (hp : p = 3) (hq0 : q ≠ 0) (hqodd : Odd q)
    {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    {a₀ a₁ b₀ b₁ c₀ c₁ : normOneUnits p q}
    (haa : normOneVal a₀ = normOneVal a₁ + 1) (hbb : normOneVal b₀ = normOneVal b₁ + 1)
    (hcc : normOneVal c₀ = normOneVal c₁ + 1)
    (hab : normOneVal a₀ ≠ normOneVal b₀) (hac : normOneVal a₀ ≠ normOneVal c₀)
    (hbc : normOneVal b₀ ≠ normOneVal c₀)
    (hnocoll : ∀ p₀ p₁ r₀ r₁ : normOneUnits p q,
      normOneVal p₀ = normOneVal p₁ + 1 → normOneVal r₀ = normOneVal r₁ + 1 →
      normOneVal p₀ ≠ normOneVal r₀ →
      normOneVal r₀ ^ e - normOneVal p₀ ^ e ≠ normOneVal r₁ ^ e - normOneVal p₁ ^ e)
    {lamP lamM : GaloisField p q} (hmaster : MasterFormula e lamP lamM)
    (hSig : lamP + lamM ≠ 0)
    (hμ : ¬(lamP - lamP ^ (3 : ℕ) = 0 ∧ lamM - lamM ^ (3 : ℕ) = 0)) : False := by sorry
