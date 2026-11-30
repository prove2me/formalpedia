-- Prove2me | Theorems.hex_70.hex_60.Thm_GlobalTheory_UnifCompare_gm_eq_of_flat_surjective
-- name    : GlobalTheory.UnifCompare.gm_eq_of_flat_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:33.100613+00:00
-- url     : https://prove2.me/theorems/7060ca10-033b-4ca5-a4c8-f0cf12e34c02
-- title:
--   Unif Compare: gm eq of flat surjective
-- statement:
--   The Unif Compare construction uses the gm eq of flat surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisedAbelianSchemesIso.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationPolarisedAbelianSchemesIso.lean#L19-L36

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_a5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreAbelianPartIso
import Definitions.hex_c6.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevelStatement
import Definitions.hex_ee.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickeningsStatement
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisedAbelianSchemesIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnifCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.UnifCompare.gm_eq_of_flat_surjective {X Y : Scheme.{0}} (π : X ⟶ Y) [Flat π] [Surjective π]
    {U V : Y.Opens} (a : Γ(Y, U)ˣ) (b : Γ(Y, V)ˣ)
    (h : ∀ x : X, π x ∈ U → π x ∈ V → gm π x U a = gm π x V b)
    {Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z) (hU : r z ∈ U) (hV : r z ∈ V) :
    gm r z U a = gm r z V b := by sorry
