-- Prove2me | Theorems.hex_79.hex_da.Thm_GlobalTheory_LogCris_fil_anti
-- name    : GlobalTheory.LogCris.fil_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:44:57.167395+00:00
-- url     : https://prove2.me/theorems/79dadfca-3174-56d8-9bbb-81b72a37fe74
-- title:
--   Log Cris: fil anti
-- statement:
--   The Log Cris construction uses the fil anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L218-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsDPMorphismBot.lean#L218-L219

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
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
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring

theorem GlobalTheory.LogCris.fil_anti (n : ℕ) {r r' : ℕ} (h : r ≤ r') : Fil L n r' ⊆ Fil L n r := by sorry
