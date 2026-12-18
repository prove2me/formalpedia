-- Prove2me | Theorems.hex_94.hex_d6.Thm_P2M_GlobalTheory_TwV_DelB_toMatrix__linEquiv_symm_mul_b28d44ebf261
-- name    : P2M_GlobalTheory_TwV_DelB_toMatrix__linEquiv_symm_mul_b28d44ebf261
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:42:05.617161+00:00
-- url     : https://prove2.me/theorems/94d6f4c7-f79f-53c7-9005-7424ea07c76a
-- title:
--   P2 M Global Theory Tw V Del B to Matrix  lin Equiv symm mul b28d44ebf261: P2 M Global Theory Tw V Del B to Matrix  lin Equiv symm mul b28d44ebf261
-- statement:
--   The P2 M Global Theory Tw V Del B to Matrix  lin Equiv symm mul b28d44ebf261 construction uses the P2 M Global Theory Tw V Del B to Matrix  lin Equiv symm mul b28d44ebf261 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChangedFrameEqCoordMulInvMulBasis.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChangedFrameEqCoordMulInvMulBasis.lean#L19-L22

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOneStatement
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameEqCoordMulInvMulBasis
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
variable {E : Type} [Field E]

theorem P2M_GlobalTheory_TwV_DelB_toMatrix__linEquiv_symm_mul_b28d44ebf261 {n : ℕ} (e : (Fin n → E) ≃ₗ[E] (Fin n → E)) :
    LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by sorry

alias «GlobalTheory».«TwV».«DelB».«toMatrix'_linEquiv_symm_mul» := P2M_GlobalTheory_TwV_DelB_toMatrix__linEquiv_symm_mul_b28d44ebf261
