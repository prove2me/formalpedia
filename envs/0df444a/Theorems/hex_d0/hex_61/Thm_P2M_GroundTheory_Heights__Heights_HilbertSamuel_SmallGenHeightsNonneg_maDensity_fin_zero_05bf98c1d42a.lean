-- Prove2me | Theorems.hex_d0.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_maDensity_fin_zero_05bf98c1d42a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_maDensity_fin_zero_05bf98c1d42a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:15:22.412626+00:00
-- url     : https://prove2.me/theorems/d0615916-6f8b-59f1-b873-bcbc572c8814
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg ma Density fin zero 05bf98c1d42a: P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg ma Density fin
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg ma Density fin zero 05bf98c1d42a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Small Gen Heights Nonneg ma Density fin zero 05bf98c1d42a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L207-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PSmallGenHeightsNonneg.lean#L207-L208

import Mathlib
import Definitions.hex_76.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StSmallGenHeightsNonneg
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallGenHeightsNonneg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_maDensity_fin_zero_05bf98c1d42a (φ : Fin 0 → (Fin 0 → ℂ) → ℝ) (z : Fin 0 → ℂ) : maDensity φ z = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SmallGenHeightsNonneg».«maDensity_fin_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_maDensity_fin_zero_05bf98c1d42a
