-- Prove2me | Theorems.hex_cf.hex_7d.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_eq_integral
-- name    : GroundTheory.Automorphic.RightCosetSpace.rconvQ_eq_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:46.297366+00:00
-- url     : https://prove2.me/theorems/cf7de451-44b4-53a3-b800-1a57e658cad5
-- title:
--   Right Coset Space: rconv Q eq integral
-- statement:
--   The Right Coset Space construction uses the rconv Q eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L336-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/IsHilbertSchmidtOfAeEqDual.lean#L336-L343

import Mathlib
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsMulLeftInvariant]
variable [IsFiniteMeasureOnCompacts μ]
variable [μ.IsMulRightInvariant] [IsFiniteMeasure (quotientMeasure Γ μ)]

theorem GroundTheory.Automorphic.RightCosetSpace.rconvQ_eq_integral (f : CompactlySupportedContinuousMap G ℂ)
    (φ : Lp ℂ 2 (quotientMeasure Γ μ)) (x : RightCosetSpace Γ) :
    rconvQ Γ μ f φ x = ∫ g, f g * φ (rightMul Γ g x) ∂μ := by sorry
