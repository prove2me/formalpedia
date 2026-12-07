-- Prove2me | Theorems.hex_9f.hex_b0.Thm_GlobalTheory_DblSiegel_vecMulVec_inl
-- name    : GlobalTheory.DblSiegel.vecMulVec_inl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:20.461106+00:00
-- url     : https://prove2.me/theorems/9fb090bb-0c6e-5521-bc38-6ee275f8ff49
-- title:
--   Dbl Siegel: vec Mul Vec inl
-- statement:
--   The Dbl Siegel construction uses the vec Mul Vec inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L155-L157

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompatStatement
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugateStatement
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblSiegel.vecMulVec_inl {n d : ℕ} (y : Fin n → AE F E) (x : Fin d → AE F E) :
    Matrix.vecMulVec y (Sum.elim x (0 : Fin d → AE F E)) = Matrix.fromCols (Matrix.vecMulVec y x) 0 := by sorry
