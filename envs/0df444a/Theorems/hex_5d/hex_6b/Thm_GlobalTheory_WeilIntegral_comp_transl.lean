-- Prove2me | Theorems.hex_5d.hex_6b.Thm_GlobalTheory_WeilIntegral_comp_transl
-- name    : GlobalTheory.WeilIntegral.comp_transl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T21:15:42.618187+00:00
-- url     : https://prove2.me/theorems/5d6b1722-c2e7-5dd7-b864-eb28a8d7fc46
-- title:
--   Weil Integral: comp transl
-- statement:
--   The Weil Integral construction uses the comp transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslatesIntoHolds.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslatesIntoHolds.lean#L55-L57

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_83.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ValuationRingHenselianAndSmoothPointsLift
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslatesIntoHolds
import Theorems.hex_17.hex_a2.Thm_GlobalTheory_GoodPoint_comp_transl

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral
variable {O : Type} [CommRing O]

theorem GlobalTheory.WeilIntegral.comp_transl {G T : Over (Sp O)} [GrpObj G] (a : specO O O ⟶ G) (w : T ⟶ G) :
    w ≫ transl a = w * (toBase T ≫ a) := by sorry
