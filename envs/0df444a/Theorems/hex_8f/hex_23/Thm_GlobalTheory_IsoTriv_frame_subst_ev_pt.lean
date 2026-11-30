-- Prove2me | Theorems.hex_8f.hex_23.Thm_GlobalTheory_IsoTriv_frame_subst_ev_pt
-- name    : GlobalTheory.IsoTriv.frame_subst_ev_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:43.798881+00:00
-- url     : https://prove2.me/theorems/8f23bbd2-17a8-5035-8025-a40917e3a170
-- title:
--   Iso Triv: frame subst ev pt
-- statement:
--   The Iso Triv construction uses the frame subst ev pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L33-L40

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_9e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnit
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dAct)

theorem GlobalTheory.IsoTriv.frame_subst_ev_pt {C : Type} [CommRing C] {d n : ℕ} {σ : Type} (b : Fin n)
    {t : Fin n × Fin d → MvPowerSeries σ C} (ht : HasSubst t) (f : PS C 1 d) :
    subst t (ev ![pt C d b] f) = subst (fun p : Fin 1 × Fin d => t (b, p.2)) f := by sorry
