-- Prove2me | Theorems.hex_94.hex_0f.Thm_GlobalTheory_UnfoldRows_det_posM_eq_one
-- name    : GlobalTheory.UnfoldRows.det_posM_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:06:04.337248+00:00
-- url     : https://prove2.me/theorems/940f1cc3-546b-5bd4-8c73-7a1bd1a2a5e2
-- title:
--   Unfold Rows: det pos M eq one
-- statement:
--   The Unfold Rows construction uses the det pos M eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLLastRowAndDetModuleUnderLeftMultiplicati.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLLastRowAndDetModuleUnderLeftMultiplicati.lean#L48-L63

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_c0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open GlobalTheory.MirTower GlobalTheory.CuspGeneric
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff blockGL uGL)
noncomputable section
open GlobalTheory GlobalTheory.UnfoldRows
open Matrix
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.UnfoldRows.det_posM_eq_one {R : Type} [CommRing R] {a : ℕ} {ι : Type} [Fintype ι] {p : ι → Fin a × Fin a}
    (hp : ∀ t, (p t).1 < (p t).2) (x : ι → R) : (1 + posM p x).det = 1 := by sorry
