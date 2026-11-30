-- Prove2me | Theorems.hex_cd.hex_17.Thm_P2M_GroundTheory_Heights__Heights_RatFibreAvoid_exists_poly_mem_span_e97d524062d7
-- name    : P2M_GroundTheory_Heights__Heights_RatFibreAvoid_exists_poly_mem_span_e97d524062d7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:56:58.819171+00:00
-- url     : https://prove2.me/theorems/cd1778fd-2ebe-5051-8c2c-f2804b199005
-- title:
--   P2 M Ground Theory Heights  Heights Rat Fibre Avoid exists poly mem span e97d524062d7: P2 M Ground Theory Heights  Heights Rat Fibre Avoid exists poly mem span e97d524062d7
-- statement:
--   The P2 M Ground Theory Heights  Heights Rat Fibre Avoid exists poly mem span e97d524062d7 construction uses the P2 M Ground Theory Heights  Heights Rat Fibre Avoid exists poly mem span e97d524062d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatFibreAvoid.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PRatFibreAvoid.lean#L15-L45

import Mathlib
import Definitions.hex_69.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StRatFibreAvoid
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_2e.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PRatFibreAvoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory ComplexSets
open GroundTheory.Heights₂.Heights.RatFibreAvoid

theorem P2M_GroundTheory_Heights__Heights_RatFibreAvoid_exists_poly_mem_span_e97d524062d7 {L : Type} [CommRing L] [IsDomain L] [Algebra ℂ L] {d : ℕ}
    (htr : Algebra.trdeg ℂ L ≤ d) (t : Fin d → L) {g : L} (hg : g ≠ 0) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧ aeval t h ∈ Ideal.span {g} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RatFibreAvoid».«exists_poly_mem_span» := P2M_GroundTheory_Heights__Heights_RatFibreAvoid_exists_poly_mem_span_e97d524062d7
