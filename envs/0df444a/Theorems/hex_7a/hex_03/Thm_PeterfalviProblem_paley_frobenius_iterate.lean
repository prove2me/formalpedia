-- Prove2me | Theorems.hex_7a.hex_03.Thm_PeterfalviProblem_paley_frobenius_iterate
-- name    : PeterfalviProblem.paley_frobenius_iterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:40:17.684057+00:00
-- url     : https://prove2.me/theorems/7a03474c-e3df-44ec-ac39-5ddb6cff1bee
-- title:
--   Peterfalvi Problem: paley frobenius iterate
-- statement:
--   Paley points are stable under the Frobenius map: `p₀ = p₁ + 1` gives
--   `p₀^{pʲ} = p₁^{pʲ} + 1`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L292-L296
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L292-L296

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.paley_frobenius_iterate {p₀ p₁ : normOneUnits p q}
    (hpp : normOneVal p₀ = normOneVal p₁ + 1) (j : ℕ) :
    normOneVal (p₀ ^ p ^ j) = normOneVal (p₁ ^ p ^ j) + 1 := by sorry
