-- Prove2me | Theorems.hex_4c.hex_73.Thm_GlobalTheory_ZarhinFam_RAct_map_E
-- name    : GlobalTheory.ZarhinFam.RAct.map_E
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:00.190686+00:00
-- url     : https://prove2.me/theorems/4c7370b5-db81-5a3d-aa88-69b665a0d12e
-- title:
--   RAct: map E
-- statement:
--   The RAct construction uses the map E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderIsRingActionOnProduct.lean#L15-L17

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

theorem GlobalTheory.ZarhinFam.RAct.map_E (f : M →* M') (x y : Fin 4 → M) (α β : Fin 4 → ℤ) :
    f (E x y α β) = E (fun k => f (x k)) (fun k => f (y k)) α β := by sorry
