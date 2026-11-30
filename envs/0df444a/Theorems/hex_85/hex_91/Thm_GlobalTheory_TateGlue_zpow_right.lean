-- Prove2me | Theorems.hex_85.hex_91.Thm_GlobalTheory_TateGlue_zpow_right
-- name    : GlobalTheory.TateGlue.zpow_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:03:16.576452+00:00
-- url     : https://prove2.me/theorems/85915ddb-6c57-5b82-aa0f-a114d43ac271
-- title:
--   Tate Glue: zpow right
-- statement:
--   The Tate Glue construction uses the zpow right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L25-L28

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue

theorem GlobalTheory.TateGlue.zpow_right {G : Type} [CommGroup G] {N P : ℕ} (h : N.Coprime P) {b : G} (hb : b ^ N = 1) :
    b ^ ((P : ℤ) * N.gcdB P) = b := by sorry
