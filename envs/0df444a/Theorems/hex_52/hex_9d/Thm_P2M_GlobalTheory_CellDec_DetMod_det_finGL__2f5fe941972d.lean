-- Prove2me | Theorems.hex_52.hex_9d.Thm_P2M_GlobalTheory_CellDec_DetMod_det_finGL__2f5fe941972d
-- name    : P2M_GlobalTheory_CellDec_DetMod_det_finGL__2f5fe941972d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:08:31.45714+00:00
-- url     : https://prove2.me/theorems/529d60e3-6eaf-52eb-bfaa-77286896128a
-- title:
--   P2 M Global Theory Cell Dec Det Mod det fin GL  2f5fe941972d: P2 M Global Theory Cell Dec Det Mod det fin GL  2f5fe941972d
-- statement:
--   The P2 M Global Theory Cell Dec Det Mod det fin GL  2f5fe941972d construction uses the P2 M Global Theory Cell Dec Det Mod det fin GL  2f5fe941972d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdeleModuleDetDiagonalUniformiserMul.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IdeleModuleDetDiagonalUniformiserMul.lean#L21-L41

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_44.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AddHaarMapMulFiniteIdeleOfUniformizerPowers
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_9f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdeleModuleDetDiagonalUniformiserMul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CellDec GlobalTheory.CellDec.DetMod

theorem P2M_GlobalTheory_CellDec_DetMod_det_finGL__2f5fe941972d {E : Type} [Field E] [NumberField E] {a : ℕ} (k : GL (Fin a) (Af E)) :
    GeneralLinearGroup.det (finGL E a k) = finId E (GeneralLinearGroup.det k) := by sorry

alias «GlobalTheory».«CellDec».«DetMod».«det_finGL'» := P2M_GlobalTheory_CellDec_DetMod_det_finGL__2f5fe941972d
