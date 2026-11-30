-- Prove2me | Theorems.hex_bb.hex_83.Thm_P2M_GlobalTheory_Dict_SumFree_move__5066557b1290
-- name    : P2M_GlobalTheory_Dict_SumFree_move__5066557b1290
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:33:57.508553+00:00
-- url     : https://prove2.me/theorems/bb8378fb-67f7-55a7-9deb-a64fc567c695
-- title:
--   P2 M Global Theory Dict Sum Free move  5066557b1290: P2 M Global Theory Dict Sum Free move  5066557b1290
-- statement:
--   The P2 M Global Theory Dict Sum Free move  5066557b1290 construction uses the P2 M Global Theory Dict Sum Free move  5066557b1290 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L205-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L205-L208

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_Dict_SumFree_move__5066557b1290 (h0 : α ≠ 0) (hm : Moves (lowD r n (cc (α : E) / (α : E))) Λ Λ'')
    (hy : y ∈ tens Λ'' N) : lowD r n ((α : E) / cc (α : E)) * y ∈ tens Λ N := by sorry

alias «GlobalTheory».«Dict».«SumFree».«move'» := P2M_GlobalTheory_Dict_SumFree_move__5066557b1290
