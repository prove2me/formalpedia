-- Prove2me | Theorems.hex_95.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NefAddBlock_red_component_b9a6f718cdba
-- name    : P2M_GroundTheory_Heights__Heights_NefAddBlock_red_component_b9a6f718cdba
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:31.982813+00:00
-- url     : https://prove2.me/theorems/957ce689-5af9-51e0-bc31-6b5d4a156e47
-- title:
--   P2 M Ground Theory Heights  Heights Nef Add Block red component b9a6f718cdba: P2 M Ground Theory Heights  Heights Nef Add Block red component b9a6f718cdba
-- statement:
--   The P2 M Ground Theory Heights  Heights Nef Add Block red component b9a6f718cdba construction uses the P2 M Ground Theory Heights  Heights Nef Add Block red component b9a6f718cdba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L25-L30

import Mathlib
import Definitions.hex_83.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_StatementsGluing
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_6f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefAddBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open GroundTheory.Heights₂.Heights.NefAddBlock
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (p : ℕ) [Fact p.Prime]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NefAddBlock_red_component_b9a6f718cdba (f : NumbersDVR.MRing ι ℤ) (b : K → ℕ) :
    Bridge.GeoNum.red p (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) =
      weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b (Bridge.GeoNum.red p f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NefAddBlock».«red_component» := P2M_GroundTheory_Heights__Heights_NefAddBlock_red_component_b9a6f718cdba
