-- Prove2me | Theorems.hex_83.hex_8d.Thm_GlobalTheory_LamF_Faithful_act_natCast
-- name    : GlobalTheory.LamF.Faithful.act_natCast
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:06.36568+00:00
-- url     : https://prove2.me/theorems/838d2adf-3dd3-55ff-b9b1-bc2a4c404c28
-- title:
--   Faithful: act nat Cast
-- statement:
--   The Faithful construction uses the act nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianScheme.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/RingOfIntegersActionInjectiveOnAbelianScheme.lean#L21-L24

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_29.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingOfIntegersActionInjectiveOnAbelianScheme
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_PrincipalDatum_act_natCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.Faithful
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {O : Type} [CommRing O]

theorem GlobalTheory.LamF.Faithful.act_natCast (act : OAct O G) (n : ℕ) : act.act (n : O) = 𝟙 G ^ n := by sorry
