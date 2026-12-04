-- Prove2me | Theorems.hex_c8.hex_4c.Thm_GlobalTheory_ThK_Dbl_Frame_int_conj
-- name    : GlobalTheory.ThK.Dbl.Frame.int_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:13:21.667157+00:00
-- url     : https://prove2.me/theorems/c84c7c8b-bb8a-513b-9273-e6936c508df6
-- title:
--   Frame: int conj
-- statement:
--   The Frame construction uses the int conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L78-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L78-L93

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
variable {S β : Type} [CommRing S] [Fintype β] [DecidableEq β]

theorem GlobalTheory.ThK.Dbl.Frame.int_conj {A : Subring S} {a g : GL β S} {l : Sˣ} (hl : a.1 = l.1 • g.1) {w : GL (β ⊕ β) S} (h : Int A w.1)
    (h' : Int A (w⁻¹).1) (x : GL (β ⊕ β) S) :
    Int A ((two a)⁻¹ * x * two a).1 ↔ Int A ((two g * w)⁻¹ * x * (two g * w)).1 := by sorry
