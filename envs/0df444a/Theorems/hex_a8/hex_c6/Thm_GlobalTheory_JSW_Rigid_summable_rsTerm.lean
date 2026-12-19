-- Prove2me | Theorems.hex_a8.hex_c6.Thm_GlobalTheory_JSW_Rigid_summable_rsTerm
-- name    : GlobalTheory.JSW.Rigid.summable_rsTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:52:08.922049+00:00
-- url     : https://prove2.me/theorems/a8c617a0-b171-5128-af73-ab03d5722b20
-- title:
--   Rigid: summable rs Term
-- statement:
--   The Rigid construction uses the summable rs Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetShalikaRigidityHolds.lean#L126-L129

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsUnitaryTwistAbsPow
import Definitions.hex_01.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormulaStatement
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLTendstoNeZeroAtOneStatement
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTerm
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetShalikaRigidityHolds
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

theorem GlobalTheory.JSW.Rigid.summable_rsTerm {a b : ℕ} {σ : CG E a} {σ' : CG E b} (hσ : σ.IsUnitary) (hσ' : σ'.IsUnitary)
    {T : Finset (HeightOneSpectrum (𝓞 E))} (hT : UnrOutside T σ) (hT' : UnrOutside T σ') {y : ℝ} (hy : 1 < y) :
    Summable fun p : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} × ℕ => rsTerm σ σ' y p.1.1 p.2 := by sorry
