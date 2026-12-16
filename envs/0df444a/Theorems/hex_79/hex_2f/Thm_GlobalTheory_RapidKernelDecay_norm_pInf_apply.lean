-- Prove2me | Theorems.hex_79.hex_2f.Thm_GlobalTheory_RapidKernelDecay_norm_pInf_apply
-- name    : GlobalTheory.RapidKernelDecay.norm_pInf_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:45:55.148879+00:00
-- url     : https://prove2.me/theorems/792f8dcf-7f2e-5d80-88ca-cacdabac5663
-- title:
--   Rapid Kernel Decay: norm p Inf apply
-- statement:
--   The Rapid Kernel Decay construction uses the norm p Inf apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecaysAtShortRationalVectorsRapidKernelOperator.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecaysAtShortRationalVectorsRapidKernelOperator.lean#L25-L26

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
import Definitions.hex_25.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysAtShortRationalVectorsRapidKernelOperator
import Theorems.hex_07.hex_cc.Thm_GlobalTheory_HCF_ModGrowth_norm_pInf_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RapidKernelDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RapidKernelDecay.norm_pInf_apply (x : Ad E) (w : InfinitePlace E) : ‖pInf E x w‖ = ‖x.1 w‖ := by sorry
