-- Prove2me | Theorems.hex_8e.hex_82.Thm_GlobalTheory_InterModel_interNumSub_bot
-- name    : GlobalTheory.InterModel.interNumSub_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:35.096646+00:00
-- url     : https://prove2.me/theorems/8e82d3db-2072-530b-afd7-1def84178add
-- title:
--   Inter Model: inter Num Sub bot
-- statement:
--   The Inter Model construction uses the inter Num Sub bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/InterNumConsEqCokernel.lean#L34-L38

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.InterModel
variable {X Z : Scheme.{0}} {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
variable (k) {ι : Type} [Fintype ι]

theorem GlobalTheory.InterModel.interNumSub_bot (L : ι → LB X) :
    interNumSub k ⊥ L = interNum k (structureModule X) L := by sorry
