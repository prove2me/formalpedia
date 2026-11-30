-- Prove2me | Theorems.hex_4e.hex_67.Thm_GlobalTheory_LBObs_isBas_opens
-- name    : GlobalTheory.LBObs.isBas_opens
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:16.969275+00:00
-- url     : https://prove2.me/theorems/4e671868-eedb-425a-88d9-3742f6cb91bd
-- title:
--   LBObs: is Bas opens
-- statement:
--   The LBObs construction uses the is Bas opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsBasOpens.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsBasOpens.lean#L46-L49

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
open GlobalTheory GlobalTheory.LBObs
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]

theorem GlobalTheory.LBObs.isBas_opens : IsBas (C := (X.Opens)ᵒᵖ) fun U ↦ U.unop := by sorry
