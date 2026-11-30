-- Prove2me | Theorems.hex_71.hex_2c.Thm_PeterfalviProblem_le_closure_orbitS
-- name    : PeterfalviProblem.le_closure_orbitS
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:07.9288+00:00
-- url     : https://prove2.me/theorems/712c8d52-a565-5134-9d2f-c7da61740604
-- title:
--   Peterfalvi Problem: le closure orbit S
-- statement:
--   For `p = 3`, the conjugates `s` of `x` such that `s x` is again a conjugate of `x` generate
--   `σ(P)`.
--
--   By `mem_orbitS_iff` and `mem_normOneUnits_iff_isSquare`, these elements are the images
--   `σ(inl a)` of the points `a` of the Paley set `T = {a : a and a + 1 are nonzero squares}` of
--   `𝔽_{3^q}`. The set `T` generates the additive group (`Paley.addClosure_paleySet_eq_top`). That
--   lemma needs `|F| ≡ 3 (mod 4)` and `|F| > 9`, which hold because `q` is odd.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L76-L141
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean#L76-L141

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.le_closure_orbitS (data : Witness p q G) (hp : p = 3) :
    data.P ≤ Subgroup.closure {s | s ∈ orbitS data ∧ s * data.s ∈ orbitS data} := by sorry
