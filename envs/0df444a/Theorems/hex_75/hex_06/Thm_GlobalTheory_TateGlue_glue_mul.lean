-- Prove2me | Theorems.hex_75.hex_06.Thm_GlobalTheory_TateGlue_glue_mul
-- name    : GlobalTheory.TateGlue.glue_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:03:18.454986+00:00
-- url     : https://prove2.me/theorems/75067d51-514c-5f8e-bf4f-51d94b0ec124
-- title:
--   Tate Glue: glue mul
-- statement:
--   The Tate Glue construction uses the glue mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoordsOfGenericPoint.lean#L43-L45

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

theorem GlobalTheory.TateGlue.glue_mul {G : Type} [CommGroup G] (N P : ℕ) (a b a' b' : G) :
    glue N P (a * a') (b * b') = glue N P a b * glue N P a' b' := by sorry
