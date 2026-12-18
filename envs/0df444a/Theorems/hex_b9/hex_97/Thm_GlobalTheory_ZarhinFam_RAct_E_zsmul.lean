-- Prove2me | Theorems.hex_b9.hex_97.Thm_GlobalTheory_ZarhinFam_RAct_E_zsmul
-- name    : GlobalTheory.ZarhinFam.RAct.E_zsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:37.711015+00:00
-- url     : https://prove2.me/theorems/b9977da6-f038-510b-bb31-c40e44962a3c
-- title:
--   RAct: E zsmul
-- statement:
--   The RAct construction uses the E zsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L26-L30

import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderIsRingActionOnProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
noncomputable section
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.RAct
variable {M M' : Type*} [CommGroup M] [CommGroup M']

theorem GlobalTheory.ZarhinFam.RAct.E_zsmul (x y : Fin 4 → M) (n : ℤ) (α β : Fin 4 → ℤ) :
    E x y (n • α) (n • β) = E x y α β ^ n := by sorry
