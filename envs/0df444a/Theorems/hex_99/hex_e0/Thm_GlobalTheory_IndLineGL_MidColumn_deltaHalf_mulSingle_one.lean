-- Prove2me | Theorems.hex_99.hex_e0.Thm_GlobalTheory_IndLineGL_MidColumn_deltaHalf_mulSingle_one
-- name    : GlobalTheory.IndLineGL.MidColumn.deltaHalf_mulSingle_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:26.807027+00:00
-- url     : https://prove2.me/theorems/99e0c6b6-c33e-5a78-a0c9-5c6d526051b4
-- title:
--   Mid Column: delta Half mul Single one
-- statement:
--   The Mid Column construction uses the delta Half mul Single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L130-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnEquiv.lean#L130-L138

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnEquiv
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.MidColumn
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.MidColumn.deltaHalf_mulSingle_one (d : Fin 3 → ℕ) (h : GL (Fin (d 1)) k) :
    deltaHalf k (fun j : Fin 3 => Fin (d j)) (Pi.mulSingle (M := fun j : Fin 3 => GL (Fin (d j)) k) 1 h) =
      absPow k ((((d 2 : ℕ) : ℂ) - (d 0 : ℕ)) / 2) (Matrix.GeneralLinearGroup.det h) := by sorry
