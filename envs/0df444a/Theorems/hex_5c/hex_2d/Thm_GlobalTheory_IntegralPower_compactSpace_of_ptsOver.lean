-- Prove2me | Theorems.hex_5c.hex_2d.Thm_GlobalTheory_IntegralPower_compactSpace_of_ptsOver
-- name    : GlobalTheory.IntegralPower.compactSpace_of_ptsOver
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:11.907153+00:00
-- url     : https://prove2.me/theorems/5c2dce14-2900-55d1-a4a9-23306ff9f636
-- title:
--   Integral Power: compact Space of pts Over
-- statement:
--   The Integral Power construction uses the compact Space of pts Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowPointIntegralPadicGroupScheme.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowPointIntegralPadicGroupScheme.lean#L82-L85

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowPointIntegralPadicGroupScheme
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Topology Filter GlobalTheory.Points
open GlobalTheory GlobalTheory.IntegralPower
variable {C : Type} [CommRing C] [TopologicalSpace C] {S : Scheme.{0}} (t : Sp C ⟶ S)
attribute [local instance] ptTopology

theorem GlobalTheory.IntegralPower.compactSpace_of_ptsOver (A : Over S) [CompactSpace (PtsOver A.hom t)] :
    CompactSpace (Over.mk t ⟶ A) := by sorry
