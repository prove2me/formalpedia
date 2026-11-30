-- Prove2me | Theorems.hex_6b.hex_37.Thm_GroundTheory_Automorphic_CompactAbelianFourier_inner_convOp_left
-- name    : GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:49:59.169706+00:00
-- url     : https://prove2.me/theorems/6b375e58-1d8f-4904-9839-bc9e98b0735d
-- title:
--   Compact Abelian Fourier: inner conv Op left
-- statement:
--   The Compact Abelian Fourier construction uses the inner conv Op left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L191-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CompactAbelianCharacters.lean#L191-L200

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
variable [SecondCountableTopology C] [MeasurableSpace C] [BorelSpace C]
  (μ : Measure C) [μ.IsHaarMeasure]
variable (ψ : C(C, ℝ))

theorem GroundTheory.Automorphic.CompactAbelianFourier.inner_convOp_left (f g : Lp ℂ 2 μ) :
    ⟪convOp μ ψ f, g⟫_ℂ = ∫ x, ∫ y, (ψ (x / y) : ℂ) * (conj (f y) * g x) ∂μ ∂μ := by sorry
