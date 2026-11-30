-- Prove2me | Theorems.hex_79.hex_6b.Thm_P2M_GlobalTheory_Shin_PrimOrth_toLin__apply_single_e4f6d4b05bc5
-- name    : P2M_GlobalTheory_Shin_PrimOrth_toLin__apply_single_e4f6d4b05bc5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:32:03.392996+00:00
-- url     : https://prove2.me/theorems/796b3945-6989-45a3-86cb-75a9ba99e32f
-- title:
--   P2 M Global Theory Shin Prim Orth to Lin  apply single e4f6d4b05bc5: P2 M Global Theory Shin Prim Orth to Lin  apply single e4f6d4b05bc5
-- statement:
--   The P2 M Global Theory Shin Prim Orth to Lin  apply single e4f6d4b05bc5 construction uses the P2 M Global Theory Shin Prim Orth to Lin  apply single e4f6d4b05bc5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierCocycleRoot.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierCocycleRoot.lean#L41-L43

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

theorem P2M_GlobalTheory_Shin_PrimOrth_toLin__apply_single_e4f6d4b05bc5 {n : ℕ} (H : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    Matrix.toLin' H (Pi.single j 1) i = H i j := by sorry

alias «GlobalTheory».«Shin».«PrimOrth».«toLin'_apply_single» := P2M_GlobalTheory_Shin_PrimOrth_toLin__apply_single_e4f6d4b05bc5
