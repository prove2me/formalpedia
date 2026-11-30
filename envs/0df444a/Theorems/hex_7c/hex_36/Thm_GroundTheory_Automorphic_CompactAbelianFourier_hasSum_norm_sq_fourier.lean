-- Prove2me | Theorems.hex_7c.hex_36.Thm_GroundTheory_Automorphic_CompactAbelianFourier_hasSum_norm_sq_fourier
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.hasSum_norm_sq_fourier
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:12.911213+00:00
-- url     : https://prove2.me/theorems/7c3694fb-c528-59a4-a2a2-005a6c9fb95f
-- title:
--   Compact Abelian Fourier: has Sum norm sq fourier
-- statement:
--   The Compact Abelian Fourier construction uses the has Sum norm sq fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L586-L597
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L586-L597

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

theorem GroundTheory.Automorphic.CompactAbelianFourier.hasSum_norm_sq_fourier (f : Lp ℂ 2 μ) :
    HasSum (fun χ : C →ₜ* Circle => ‖⟪charL2 μ χ, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by sorry
