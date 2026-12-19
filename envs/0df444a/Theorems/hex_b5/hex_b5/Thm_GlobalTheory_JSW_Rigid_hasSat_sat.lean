-- Prove2me | Theorems.hex_b5.hex_b5.Thm_GlobalTheory_JSW_Rigid_hasSat_sat
-- name    : GlobalTheory.JSW.Rigid.hasSat_sat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T01:55:45.144069+00:00
-- url     : https://prove2.me/theorems/b5b5b2b5-bafe-5e54-87d1-8689deddc147
-- title:
--   Rigid: has Sat sat
-- statement:
--   The Rigid construction uses the has Sat sat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L231-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L231-L235

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOneStatement
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetShalikaRigidityHolds
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_1d.hex_55.Thm_GlobalTheory_JSLog_hasSat_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Rigid
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSW.Rigid.hasSat_sat {a : ℕ} {σ : CG E a} {T : Finset (HeightOneSpectrum (𝓞 E))} (h : UnrOutside T σ)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ T) : σ.HasSat w (sat σ w) := by sorry
