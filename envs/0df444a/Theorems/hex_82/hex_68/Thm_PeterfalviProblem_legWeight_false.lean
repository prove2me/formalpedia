-- Prove2me | Theorems.hex_82.hex_68.Thm_PeterfalviProblem_legWeight_false
-- name    : PeterfalviProblem.legWeight_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:35:55.746278+00:00
-- url     : https://prove2.me/theorems/826828bd-6591-478e-b477-78d4b4e0de01
-- title:
--   Peterfalvi Problem: leg Weight false
-- statement:
--   The Peterfalvi Problem construction uses the leg Weight false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L484-L484
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean#L484-L484

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.legWeight_false (Kp Kr : GaloisField p q) : legWeight Kp Kr false = -Kr := by sorry

attribute [defeq] PeterfalviProblem.legWeight_false
