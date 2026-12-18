-- Prove2me | Theorems.hex_7a.hex_d9.Thm_GlobalTheory_TopDict_coef_mul
-- name    : GlobalTheory.TopDict.coef_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:34:21.237481+00:00
-- url     : https://prove2.me/theorems/7ad9c936-1911-5291-b4ce-7685f4a9f527
-- title:
--   Top Dict: coef mul
-- statement:
--   The Top Dict construction uses the coef mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L72-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridFramesDoublingPolynomialExists.lean#L72-L96

import Mathlib
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Definitions.hex_17.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstIsFinFFrames
import Definitions.hex_87.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinFSndFrames
import Definitions.hex_dc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialVectorMaximalCompactMovedBases
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFramesDoublingPolynomialExists
import Theorems.hex_b1.hex_fe.Thm_Formalism_FourierDecayAlt_P_GermSumLattices_coef_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory GlobalTheory.TopDict
open Matrix

theorem GlobalTheory.TopDict.coef_mul {m n : ℕ} {s B₁ B₂ : Matrix (Fin n) (Fin n) ℂ} {s' C₁ C₂ : Matrix (Fin m) (Fin m) ℂ} {e₁ e₂ : Fin n → Bool}
    {d₁ d₂ : Fin m → Bool} (h₁ : IsEigB s B₁ e₁) (h₂ : IsEigB s B₂ e₂) (k₁ : IsEigB s' C₁ d₁) (k₂ : IsEigB s' C₂ d₂)
    (v w : Fin m × Fin n) :
    ∑ b, coef B₁ B₂ C₁ C₂ e₁ d₁ v b * coef B₂ B₁ C₂ C₁ e₂ d₂ b w = if w = v then 1 else 0 := by sorry
