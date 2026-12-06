-- Prove2me | Theorems.hex_4d.hex_82.Thm_GlobalTheory_EisMidParam_mul_first_column_of_unit_column
-- name    : GlobalTheory.EisMidParam.mul_first_column_of_unit_column
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:13:13.375323+00:00
-- url     : https://prove2.me/theorems/4d8216b7-e1fa-5af1-b433-eaf21a89f0b0
-- title:
--   Eis Mid Param: mul first column of unit column
-- statement:
--   The Eis Mid Param construction uses the mul first column of unit column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsExist.lean#L83-L86

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_da.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.EisMidParam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.EisMidParam.mul_first_column_of_unit_column {r : ℕ} (M : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) (X : Matrix (Fin n) (Fin (r + 1)) E)
    (i : Fin n) (j : Fin 1) :
    (M * adMat F (col0 X)) i j = (M *ᵥ GlobalTheory.EisMidHt.adVec F (GlobalTheory.EisMidHt.firstColumn X)) i := by sorry
