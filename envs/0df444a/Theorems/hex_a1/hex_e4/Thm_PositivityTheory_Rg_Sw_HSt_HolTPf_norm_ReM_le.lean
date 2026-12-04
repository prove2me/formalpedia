-- Prove2me | Theorems.hex_a1.hex_e4.Thm_PositivityTheory_Rg_Sw_HSt_HolTPf_norm_ReM_le
-- name    : PositivityTheory.Rg.Sw.HSt.HolTPf.norm_ReM_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:46.439884+00:00
-- url     : https://prove2.me/theorems/a1e40fc8-76dd-5081-81a2-8f11a97a4ac7
-- title:
--   Hol TPf: norm Re M le
-- statement:
--   The Hol TPf construction uses the norm Re M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L246-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/ZOfSurjBdd.lean#L246-L261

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

theorem PositivityTheory.Rg.Sw.HSt.HolTPf.norm_ReM_le (W : Fin n → Fin n → ℂ) : ‖toP (ReM W)‖ ≤ ‖W‖ := by sorry
