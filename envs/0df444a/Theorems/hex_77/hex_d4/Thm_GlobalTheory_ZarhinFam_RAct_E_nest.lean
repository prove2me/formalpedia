-- Prove2me | Theorems.hex_77.hex_d4.Thm_GlobalTheory_ZarhinFam_RAct_E_nest
-- name    : GlobalTheory.ZarhinFam.RAct.E_nest
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:39:32.917781+00:00
-- url     : https://prove2.me/theorems/77d41e08-c72b-5151-8ee0-47ae3974968e
-- title:
--   RAct: E nest
-- statement:
--   The RAct construction uses the E nest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L39-L43

import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderIsRingActionOnProduct
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.ZarhinFam.RAct.E_nest (x y : Fin 4 → M) (a b c e : Fin 4 → Fin 4 → ℤ) (gm dl : Fin 4 → ℤ) :
    E (fun j => E x y (a j) (b j)) (fun j => E x y (c j) (e j)) gm dl =
      E x y (∑ j, (gm j • a j + dl j • c j)) (∑ j, (gm j • b j + dl j • e j)) := by sorry
