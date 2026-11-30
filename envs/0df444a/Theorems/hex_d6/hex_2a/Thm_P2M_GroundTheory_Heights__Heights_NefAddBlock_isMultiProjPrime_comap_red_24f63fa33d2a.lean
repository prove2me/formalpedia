-- Prove2me | Theorems.hex_d6.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_NefAddBlock_isMultiProjPrime_comap_red_24f63fa33d2a
-- name    : P2M_GroundTheory_Heights__Heights_NefAddBlock_isMultiProjPrime_comap_red_24f63fa33d2a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:54:08.637831+00:00
-- url     : https://prove2.me/theorems/d62a066a-478d-4907-90c8-e0ef7f9364ed
-- title:
--   P2 M Ground Theory Heights  Heights Nef Add Block is Multi Proj Prime comap red 24f63fa33d2a: P2 M Ground Theory Heights  Heights Nef Add Block is Multi Proj Prime comap red 24f63fa33d2a
-- statement:
--   The P2 M Ground Theory Heights  Heights Nef Add Block is Multi Proj Prime comap red 24f63fa33d2a construction uses the P2 M Ground Theory Heights  Heights Nef Add Block is Multi Proj Prime comap red 24f63fa33d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PNefAddBlock.lean#L32-L40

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

theorem P2M_GroundTheory_Heights__Heights_NefAddBlock_isMultiProjPrime_comap_red_24f63fa33d2a {Q : Ideal (NumbersDVR.MRing ι (ZMod p))}
    (hQ : NumbersDVR.IsMultiProjPrime Q) :
    Geo.IsMultiProjPrime (Q.comap (Bridge.GeoNum.red p)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NefAddBlock».«isMultiProjPrime_comap_red» := P2M_GroundTheory_Heights__Heights_NefAddBlock_isMultiProjPrime_comap_red_24f63fa33d2a
