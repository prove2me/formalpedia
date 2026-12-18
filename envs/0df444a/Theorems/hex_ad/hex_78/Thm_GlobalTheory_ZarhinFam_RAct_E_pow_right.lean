-- Prove2me | Theorems.hex_ad.hex_78.Thm_GlobalTheory_ZarhinFam_RAct_E_pow_right
-- name    : GlobalTheory.ZarhinFam.RAct.E_pow_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:40:08.960701+00:00
-- url     : https://prove2.me/theorems/ad780f94-641b-5390-966f-82211a949132
-- title:
--   RAct: E pow right
-- statement:
--   The RAct construction uses the E pow right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L55-L58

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

theorem GlobalTheory.ZarhinFam.RAct.E_pow_right (x y : Fin 4 → M) (n : ℕ) (α β : Fin 4 → ℤ) :
    E x (fun k => y k ^ n) α β = E x y α ((n : ℤ) • β) := by sorry
