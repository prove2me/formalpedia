-- Prove2me | Theorems.hex_95.hex_90.Thm_GroundTheory_Automorphic_RightCosetSpace_hasSum_integral_conj_isConj
-- name    : GroundTheory.Automorphic.RightCosetSpace.hasSum_integral_conj_isConj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:44.354842+00:00
-- url     : https://prove2.me/theorems/9590dfac-9526-54b5-9950-f244fefe54da
-- title:
--   Right Coset Space: has Sum integral conj is Conj
-- statement:
--   The Right Coset Space construction uses the has Sum integral conj is Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L238-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaGeometric.lean#L238-L301

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsMulRightInvariant]

theorem GroundTheory.Automorphic.RightCosetSpace.hasSum_integral_conj_isConj (f : CompactlySupportedContinuousMap G ℂ) (γ : Γ) :
    HasSum (fun i : {γ' : Γ // IsConj γ γ'} =>
        ∫ x in fundamentalDomain Γ, f (x⁻¹ * (i.1 : G) * x) ∂μ)
      (∫ x, conjOrbitFun (centralizerIn Γ γ) (centralizerIn_le_centralizer Γ γ) f x
        ∂quotientMeasure (centralizerIn Γ γ) μ) := by sorry
