-- Prove2me | Theorems.hex_b5.hex_42.Thm_PeterfalviProblem_false_of_frobenius_exponent
-- name    : PeterfalviProblem.false_of_frobenius_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:37:37.517381+00:00
-- url     : https://prove2.me/theorems/b5425919-c447-5f0c-a948-b7a813fecaca
-- title:
--   Peterfalvi Problem: false of frobenius exponent
-- statement:
--   **The Frobenius case.** Let `p = 3`, and suppose that `g w = wᵉ g` for all `w ∈ σ(U)`, where
--   `uᵉ = u^{3ʲ}` for every norm-one `u`. Then we reach a contradiction.
--
--   The map `σ(inl s) ↦ σ(inl s^{3ʲ})` is multiplicative on `σ(P)`, because `s ↦ s^{3ʲ}` is additive
--   in characteristic three. So the relation family satisfies the hypothesis of
--   `commute_conj_of_le_closure_twisted`. The generating set of `le_closure_orbitS`, moved by this
--   bijection, still generates `σ(P)`. Hence `x` commutes with `g⁻¹ x g`, which contradicts
--   `not_commute_conj`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L151-L298
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L151-L298

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.false_of_frobenius_exponent (data : Witness p q G) (hp : p = 3)
    {e j : ℕ} (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (hfrob : ∀ u : normOneUnits p q, u ^ e = u ^ 3 ^ j) : False := by sorry
