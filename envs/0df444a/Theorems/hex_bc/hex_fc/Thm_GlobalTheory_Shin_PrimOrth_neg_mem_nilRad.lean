-- Prove2me | Theorems.hex_bc.hex_fc.Thm_GlobalTheory_Shin_PrimOrth_neg_mem_nilRad
-- name    : GlobalTheory.Shin.PrimOrth.neg_mem_nilRad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:36.198812+00:00
-- url     : https://prove2.me/theorems/bcfc26e7-60ff-4e9d-8838-bd75de78c7f9
-- title:
--   Prim Orth: neg mem nil Rad
-- statement:
--   The Prim Orth construction uses the neg mem nil Rad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierCocycleRoot.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierCocycleRoot.lean#L66-L71

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.PrimOrth.neg_mem_nilRad {V : Type} [AddCommGroup V] [Module F V] {A : Submodule F V} {h : Module.End F V}
    (hh : h ∈ nilRad A) : -h ∈ nilRad A := by sorry
