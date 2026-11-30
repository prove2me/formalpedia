-- Prove2me | Theorems.hex_72.hex_b8.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_charL2_toLp
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.inner_charL2_toLp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:16.198505+00:00
-- url     : https://prove2.me/theorems/72b8f2e4-b57d-52a1-8537-68c3d9aa5507
-- title:
--   Compact Abelian Fourier: inner char L2 to Lp
-- statement:
--   The Compact Abelian Fourier construction uses the inner char L2 to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L599-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L599-L605

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_e9.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCharNeOne
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MeasureTheory Filter Topology Module End
open scoped InnerProductSpace ComplexConjugate ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.CompactAbelianFourier
noncomputable section
set_option linter.unusedSectionVars false
variable {C : Type*} [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  [T2Space C]
variable [MeasurableSpace C] [BorelSpace C] (μ : Measure C) [μ.IsHaarMeasure]
variable [IsProbabilityMeasure μ]

theorem GroundTheory.Automorphic.CompactAbelianFourier.inner_charL2_toLp (χ : C →ₜ* Circle) (f : C(C, ℂ)) :
    ⟪charL2 μ χ, ContinuousMap.toLp 2 μ ℂ f⟫_ℂ = ∫ x, conj (χ x : ℂ) * f x ∂μ := by sorry
