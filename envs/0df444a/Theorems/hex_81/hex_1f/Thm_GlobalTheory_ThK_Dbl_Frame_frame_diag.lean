-- Prove2me | Theorems.hex_81.hex_1f.Thm_GlobalTheory_ThK_Dbl_Frame_frame_diag
-- name    : GlobalTheory.ThK.Dbl.Frame.frame_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:13:19.334707+00:00
-- url     : https://prove2.me/theorems/811f62ed-87b8-58ba-bae7-782c3a603fc4
-- title:
--   Frame: frame diag
-- statement:
--   The Frame construction uses the frame diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L26-L29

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

theorem GlobalTheory.ThK.Dbl.Frame.frame_diag (g T : GL β S) (a : S) : (two g * wit a T).1 * (fromRows 1 0 : Matrix (β ⊕ β) β S) = diagCols β * g.1 := by sorry
