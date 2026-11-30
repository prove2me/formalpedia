-- Prove2me | Theorems.hex_6b.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_mem_coordIdeal_of_isHomogeneous__dd8b35ea85db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_mem_coordIdeal_of_isHomogeneous__dd8b35ea85db
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:49.443125+00:00
-- url     : https://prove2.me/theorems/6baa3a4f-1a42-5494-b3bf-0a67584e56e3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure mem coord Ideal of is Homogeneous  dd8b35ea85db: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Sym
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure mem coord Ideal of is Homogeneous  dd8b35ea85db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution L2 Symmetric Measure mem coord Ideal of is Homogeneous  dd8b35ea85db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MemCoordIdealOfIsHomogeneous.lean#L29-L31

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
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
open scoped ComplexConjugate ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionL2SymmetricMeasure
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_mem_coordIdeal_of_isHomogeneous__dd8b35ea85db {Ω : Type*} [CommRing Ω] [Algebra ℤ Ω] (x : J → Ω)
    {f : MvPolynomial J ℤ} {n : ℕ} (hf : f.IsHomogeneous n) (h : aeval x f = 0) : f ∈ coordIdeal ℤ x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionL2SymmetricMeasure».«mem_coordIdeal_of_isHomogeneous'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionL2SymmetricMeasure_mem_coordIdeal_of_isHomogeneous__dd8b35ea85db
