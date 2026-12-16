-- Prove2me | Theorems.hex_8c.hex_7b.Thm_GlobalTheory_PolFan_sum_eq_sum_emb
-- name    : GlobalTheory.PolFan.sum_eq_sum_emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:02.987472+00:00
-- url     : https://prove2.me/theorems/8c7bf511-36c8-5bcd-84c7-ab37278aeb98
-- title:
--   Pol Fan: sum eq sum emb
-- statement:
--   The Pol Fan construction uses the sum eq sum emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L71-L74

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.sum_eq_sum_emb {M : Type} [AddCommMonoid M] {m k : ℕ} (s : Fin k ↪ Fin m) (g : Fin m → M)
    (h : ∀ i, g i ≠ 0 → ∃ j, s j = i) : ∑ i, g i = ∑ j, g (s j) := by sorry
