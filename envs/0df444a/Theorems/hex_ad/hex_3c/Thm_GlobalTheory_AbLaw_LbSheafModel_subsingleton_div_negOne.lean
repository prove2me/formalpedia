-- Prove2me | Theorems.hex_ad.hex_3c.Thm_GlobalTheory_AbLaw_LbSheafModel_subsingleton_div_negOne
-- name    : GlobalTheory.AbLaw.LbSheafModel.subsingleton_div_negOne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:02.27766+00:00
-- url     : https://prove2.me/theorems/ad3cc60e-b3c9-5fa0-b5a4-f3b33d86f0e7
-- title:
--   Lb Sheaf Model: subsingleton div neg One
-- statement:
--   The Lb Sheaf Model construction uses the subsingleton div neg One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/NotExistsOfSubsingleton.lean#L64-L68

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open Geo.Tor
variable (R : Type) [CommRing R] [IsDomain R]

theorem GlobalTheory.AbLaw.LbSheafModel.subsingleton_div_negOne :
    Subsingleton (LB.Sec (LB.div (SheafModel.negOne R) (Inh.trivLB (PSpace R 1)))) := by sorry
