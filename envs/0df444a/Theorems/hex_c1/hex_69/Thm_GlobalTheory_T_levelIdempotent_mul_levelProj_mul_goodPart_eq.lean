-- Prove2me | Theorems.hex_c1.hex_69.Thm_GlobalTheory_T_levelIdempotent_mul_levelProj_mul_goodPart_eq
-- name    : GlobalTheory.T.levelIdempotent_mul_levelProj_mul_goodPart_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:37:40.889647+00:00
-- url     : https://prove2.me/theorems/c169221e-b5e0-5b75-b67d-87ee3f9de14d
-- title:
--   T: level Idempotent mul level Proj mul good Part eq
-- statement:
--   The T construction uses the level Idempotent mul level Proj mul good Part eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIdempotentMulLevelProjMulGoodPartEqStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelIdempotentMulLevelProjMulGoodPartEqStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEq
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_b0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIdempotentMulLevelProjMulGoodPartEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Matrix
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levelIdempotent_mul_levelProj_mul_goodPart_eq : ∀ {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type} (B : BlockDat K G Pl0) (ℓ : Lvl K G) (v0 : InfinitePlace K) (s : ℕ), BlockHyp B ℓ v0 s → B.S.lvlE B.r ℓ.P ℓ.ψ * B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ = B.vE ℓ := by sorry
