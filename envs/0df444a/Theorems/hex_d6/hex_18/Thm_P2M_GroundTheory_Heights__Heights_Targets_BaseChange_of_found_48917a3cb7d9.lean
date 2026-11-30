-- Prove2me | Theorems.hex_d6.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Targets_BaseChange_of_found_48917a3cb7d9
-- name    : P2M_GroundTheory_Heights__Heights_Targets_BaseChange_of_found_48917a3cb7d9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:38:28.323317+00:00
-- url     : https://prove2.me/theorems/d618d4b3-1747-5f69-a77d-8184364652c0
-- title:
--   P2 M Ground Theory Heights  Heights Targets Base Change of found 48917a3cb7d9: P2 M Ground Theory Heights  Heights Targets Base Change of found 48917a3cb7d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Base Change of found 48917a3cb7d9 construction uses the P2 M Ground Theory Heights  Heights Targets Base Change of found 48917a3cb7d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/BaseChange.lean#L48-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/BaseChange.lean#L48-L84

import Mathlib
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_5a.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChangeMinimal
import Definitions.hex_3b.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsBaseChangeRelabel
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_e4.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_BaseChange
import Theorems.hex_28.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUnique_of_found_2d171972a414

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver)
noncomputable section
universe u u' v w
open BaseChange

theorem P2M_GroundTheory_Heights__Heights_Targets_BaseChange_of_found_48917a3cb7d9 (hN : IntNumIsFieldIntersection.Statement.{u})
    (hUq : FieldNumbers.IntNumUnique.Statement.{u}) (hBase : FieldNumbers.IntNumBase.Statement.{u})
    (hN' : IntNumIsFieldIntersection.Statement.{u'})
    (hUq' : FieldNumbers.IntNumUnique.Statement.{u'})
    (hBase' : FieldNumbers.IntNumBase.Statement.{u'})
    (hBC : FieldNumbers.IntNumBaseChange.Statement.{u, u'}) (hAs : IntNumAssoc.Statement.{u'})
    (F : Type u) (F' : Type u') [Field F] [Field F'] [Algebra F F'] {K : Type} [Fintype K]
    (ι : K → Type) [∀ k, Fintype (ι k)] : ReciprocityTheory.ChartRestriction.G.AI.I1.BaseChangeStatement F F' ι := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«BaseChange».«of_found» := P2M_GroundTheory_Heights__Heights_Targets_BaseChange_of_found_48917a3cb7d9
