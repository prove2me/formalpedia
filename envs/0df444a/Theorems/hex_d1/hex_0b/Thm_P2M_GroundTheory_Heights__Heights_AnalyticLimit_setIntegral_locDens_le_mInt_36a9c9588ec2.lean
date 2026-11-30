-- Prove2me | Theorems.hex_d1.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_setIntegral_locDens_le_mInt_36a9c9588ec2
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_setIntegral_locDens_le_mInt_36a9c9588ec2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:57:01.487204+00:00
-- url     : https://prove2.me/theorems/d10bfc8b-29d9-40c8-a87c-f7cfeddfa885
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit set Integral loc Dens le m Int 36a9c9588ec2: P2 M Ground Theory Heights  Heights Analytic Limit set Integral loc Dens le m Int 36a9c9588ec2
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit set Integral loc Dens le m Int 36a9c9588ec2 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit set Integral loc Dens le m Int 36a9c9588ec2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L104-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/IntegrableOfTendstoOfIntegralLe.lean#L104-L148

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_setIntegral_locDens_le_mInt_36a9c9588ec2 [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Ψ : Fin D → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (hpsh : ∀ i, IsPsh A (Ψ i))
    (j : Fin A.n) (K : Set (Fin D → ℂ)) (hKt : K ⊆ (A.chart j).target) (hK : IsCompact K) :
    ∫ y in K, locDens A Ψ j y ≤ mInt A Ψ (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«setIntegral_locDens_le_mInt» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_setIntegral_locDens_le_mInt_36a9c9588ec2
