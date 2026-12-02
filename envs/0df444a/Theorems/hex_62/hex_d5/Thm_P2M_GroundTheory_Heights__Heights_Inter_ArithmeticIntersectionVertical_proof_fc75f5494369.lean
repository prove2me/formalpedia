-- Prove2me | Theorems.hex_62.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionVertical_proof_fc75f5494369
-- name    : P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionVertical_proof_fc75f5494369
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:45:45.110189+00:00
-- url     : https://prove2.me/theorems/62d51451-e546-56ea-9a1a-bf38aacd1471
-- title:
--   P2 M Ground Theory Heights  Heights Inter Arithmetic Intersection Vertical proof fc75f5494369: P2 M Ground Theory Heights  Heights Inter Arithmetic Intersection Vertical proof fc75f5494369
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Arithmetic Intersection Vertical proof fc75f5494369 construction uses the P2 M Ground Theory Heights  Heights Inter Arithmetic Intersection Vertical proof fc75f5494369 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ImportsAlt.lean#L13-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/ImportsAlt.lean#L13-L90

import Mathlib
import Definitions.hex_52.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalSpanTwo
import Definitions.hex_7e.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImageVarIdBotTwo
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_81.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsAlt
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_9e.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
import Theorems.hex_f3.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjectivePoint_proof_8635eeb8fcd1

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 PointVertical

theorem P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionVertical_proof_fc75f5494369
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hR4 : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hPC : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjContractStatement F ι ι')
    (hPD : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjDegStatement F ι ι')
    (hDeg : VerticalDegree.Statement) :
    ArithmeticIntersectionVertical.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«ArithmeticIntersectionVertical».«proof» := P2M_GroundTheory_Heights__Heights_Inter_ArithmeticIntersectionVertical_proof_fc75f5494369
