-- Prove2me | Theorems.hex_d0.hex_bb.Thm_GlobalTheory_MixWCharP_Ev_fromCols_mul_blockDiag_transpose
-- name    : GlobalTheory.MixWCharP.Ev.fromCols_mul_blockDiag_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:13:05.805487+00:00
-- url     : https://prove2.me/theorems/d0bb9f1c-18be-521f-8ee5-3824547a57a2
-- title:
--   Ev: from Cols mul block Diag transpose
-- statement:
--   The Ev construction uses the from Cols mul block Diag transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromColsMulBlockDiagTranspose.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromColsMulBlockDiagTranspose.lean#L19-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_c9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMemStatement
import Definitions.hex_72.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperatorStatement
import Definitions.hex_74.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMulBlockDiagTranspose
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWCharP GlobalTheory.MixWCharP.Ev

theorem GlobalTheory.MixWCharP.Ev.fromCols_mul_blockDiag_transpose {R : Type} [CommRing R] {m a b : Type} [Fintype a] [Fintype b]
    (z₁ z₂ : Matrix m b R) (A : Matrix a b R) :
    Matrix.fromCols z₁ z₂ * (Matrix.fromBlocks A 0 0 A)ᵀ = Matrix.fromCols (z₁ * Aᵀ) (z₂ * Aᵀ) := by sorry
