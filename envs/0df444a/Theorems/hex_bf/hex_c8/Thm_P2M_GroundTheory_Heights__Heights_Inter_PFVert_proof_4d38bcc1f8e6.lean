-- Prove2me | Theorems.hex_bf.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:56:44.565161+00:00
-- url     : https://prove2.me/theorems/bfc8f218-6c53-5d1c-a886-4c632d0e8595
-- title:
--   P2 M Ground Theory Heights  Heights Inter PFVert proof 4d38bcc1f8e6: P2 M Ground Theory Heights  Heights Inter PFVert proof 4d38bcc1f8e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter PFVert proof 4d38bcc1f8e6 construction uses the P2 M Ground Theory Heights  Heights Inter PFVert proof 4d38bcc1f8e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFVert.lean#L68-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPFVert.lean#L68-L87

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_7d.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFVert
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_1a.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFVert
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open ProjectionFormulaVertical

theorem P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hR4 : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hCMF : ContractMixedFieldStatement) :
    PFVert.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PFVert».«proof» := P2M_GroundTheory_Heights__Heights_Inter_PFVert_proof_4d38bcc1f8e6
