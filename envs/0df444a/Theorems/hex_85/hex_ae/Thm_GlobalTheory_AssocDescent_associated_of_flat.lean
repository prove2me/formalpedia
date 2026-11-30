-- Prove2me | Theorems.hex_85.hex_ae.Thm_GlobalTheory_AssocDescent_associated_of_flat
-- name    : GlobalTheory.AssocDescent.associated_of_flat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:06:41.626971+00:00
-- url     : https://prove2.me/theorems/85ae51d4-af5c-453c-ac4d-159fae2ae41b
-- title:
--   Assoc Descent: associated of flat
-- statement:
--   The Assoc Descent construction uses the associated of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LbIsoOfAssociatedGermsFlat.lean#L40-L48

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_2f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoOfAssociatedGermsFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AssocDescent
variable {X Y : Scheme.{0}}

theorem GlobalTheory.AssocDescent.associated_of_flat [IsIntegral X] (f : Y ⟶ X) [Flat f] (y : Y) {a b : X.presheaf.stalk (f y)}
    (h : Associated ((f.stalkMap y).hom a) ((f.stalkMap y).hom b)) : Associated a b := by sorry
