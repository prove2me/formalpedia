-- Prove2me | Theorems.hex_6e.hex_b3.Thm_GlobalTheory_EtaVal_RatBound_le_addVal_prod_sum
-- name    : GlobalTheory.EtaVal.RatBound.le_addVal_prod_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:04:41.691795+00:00
-- url     : https://prove2.me/theorems/6eb366e6-c1c5-5a13-ba4a-78e4877889a6
-- title:
--   Rat Bound: le add Val prod sum
-- statement:
--   The Rat Bound construction uses the le add Val prod sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CardMulLeAddValEtaExpr.lean#L37-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/CardMulLeAddValEtaExpr.lean#L37-L48

import Mathlib
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CardMulLeAddValEtaExpr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaVal GlobalTheory.EtaVal.RatBound

theorem GlobalTheory.EtaVal.RatBound.le_addVal_prod_sum {K : Type} [CommRing K] (ν : AddValuation K (WithTop ℚ)) {G J : Type} [Fintype G]
    [Fintype J] {n : ℕ} (cf : J → ℤ) (a : G → J → Fin n → K) (t : ℚ)
    (h : ∀ g j, (t : WithTop ℚ) ≤ ∑ b, ν (a g j b)) :
    (((Fintype.card G : ℚ) * t : ℚ) : WithTop ℚ) ≤ ν (∏ g, ∑ j, (cf j : K) * ∏ b, a g j b) := by sorry
