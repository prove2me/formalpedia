-- Prove2me | Theorems.hex_6a.hex_24.Thm_GlobalTheory_SubgroupUnfold_ae_mem_orbit_satFrames
-- name    : GlobalTheory.SubgroupUnfold.ae_mem_orbit_satFrames
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:12.322893+00:00
-- url     : https://prove2.me/theorems/6a248969-cdfb-5c95-9bcb-74e7bf3050e1
-- title:
--   Subgroup Unfold: ae mem orbit sat Frames
-- statement:
--   The Subgroup Unfold construction uses the ae mem orbit sat Frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalSetConjFiniteIndexSubgroup.lean#L146-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalSetConjFiniteIndexSubgroup.lean#L146-L198

import Mathlib
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_df.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetSatFrames
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.LevGeo
open scoped ENNReal
open GlobalTheory GlobalTheory.SubgroupUnfold
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.SubgroupUnfold.ae_mem_orbit_satFrames (Y : Data E r) {x0' : Frame Y.Ψ r} (ho' : IsOrth Y x0')
    {FF' : Set (V (nd Y))} (hF' : IsFundSet Y x0' FF') {x1 : Frame Y.Ψ r} (ho1 : IsOrth Y x1)
    {h : GL (Fin r) E} (hh : IsIsom Y.Gm h) :
    ∀ᵐ z ∂muF Y x1, ∃ γ' ∈ Y.Γ, lact (γ'⁻¹ * h) (cpt Y x1 z) ∈ GlobalTheory.Unfold.satFrames Y x0' FF' := by sorry
