-- Prove2me | Theorems.hex_d7.hex_72.Thm_P2M_GlobalTheory_TautFlag_grLB_zero___577605d6bcb1
-- name    : P2M_GlobalTheory_TautFlag_grLB_zero___577605d6bcb1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:44.341818+00:00
-- url     : https://prove2.me/theorems/d7722f7d-e7b2-5acd-bede-a0a4784670f6
-- title:
--   P2 M Global Theory Taut Flag gr LB zero   577605d6bcb1: P2 M Global Theory Taut Flag gr LB zero   577605d6bcb1
-- statement:
--   The P2 M Global Theory Taut Flag gr LB zero   577605d6bcb1 construction uses the P2 M Global Theory Taut Flag gr LB zero   577605d6bcb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstIsometricDualO1.lean#L39-L48

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_b3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstIsometricDualO1
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_HermFrame_IsHermFrame_quot
import Theorems.hex_8c.hex_d5.Thm_GlobalTheory_HermFrame_IsPosFrame_quot
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh
open GlobalTheory GlobalTheory.TautFlag

theorem P2M_GlobalTheory_TautFlag_grLB_zero___577605d6bcb1 (σ : ℤ →+* ℂ) (j : Fin 2) {y : CxPts (PSpace.str ℤ 1) σ}
    (hy : y ∈ ptsIn (PSpace.str ℤ 1) σ (chart ℤ 1 j)) :
    ((VMetric.grLB flag 0 stdH.cInf).φ σ).φ (adapt₀ j).quot y = -Real.log (nsqV j y).re := by sorry

alias «GlobalTheory».«TautFlag».«grLB_zero_φ» := P2M_GlobalTheory_TautFlag_grLB_zero___577605d6bcb1
