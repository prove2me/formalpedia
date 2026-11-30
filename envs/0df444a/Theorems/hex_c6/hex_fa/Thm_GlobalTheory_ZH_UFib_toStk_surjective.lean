-- Prove2me | Theorems.hex_c6.hex_fa.Thm_GlobalTheory_ZH_UFib_toStk_surjective
-- name    : GlobalTheory.ZH.UFib.toStk_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:30:49.600053+00:00
-- url     : https://prove2.me/theorems/c6fa27f6-3175-5ea0-98e5-b87ca6ede0b7
-- title:
--   UFib: to Stk surjective
-- statement:
--   The UFib construction uses the to Stk surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SameCoordsOfGermsCommonUnit.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SameCoordsOfGermsCommonUnit.lean#L21-L24

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_aa.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SameCoordsOfGermsCommonUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.UFib

theorem GlobalTheory.ZH.UFib.toStk_surjective {F : Type} [Field F] (y : Sp F) : Function.Surjective (toStk y) := by sorry
