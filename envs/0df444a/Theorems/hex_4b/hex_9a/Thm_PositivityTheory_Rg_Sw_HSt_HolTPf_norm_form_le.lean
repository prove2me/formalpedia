-- Prove2me | Theorems.hex_4b.hex_9a.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_form_le
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.norm_form_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:23:14.379366+00:00
-- url     : https://prove2.me/theorems/4b9ad6c5-d3af-57ce-9f89-c52631bdeb3f
-- title:
--   Hol TPf: norm form le
-- statement:
--   The Hol TPf construction uses the norm form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L89-L105

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.norm_form_le (M : Fin n → Fin n → ℂ) (v : Fin n → ℂ) :
    ‖star v ⬝ᵥ (Matrix.of M *ᵥ v)‖ ≤ (n : ℝ) ^ 2 * ‖M‖ * ‖v‖ ^ 2 := by sorry
