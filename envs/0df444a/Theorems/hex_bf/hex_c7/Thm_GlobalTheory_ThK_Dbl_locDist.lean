-- Prove2me | Theorems.hex_bf.hex_c7.Thm_GlobalTheory_ThK_Dbl_locDist
-- name    : GlobalTheory.ThK.Dbl.locDist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:30:08.962639+00:00
-- url     : https://prove2.me/theorems/bfc70280-8a1d-5da1-b916-69af1ae18c7d
-- title:
--   Dbl: loc Dist
-- statement:
--   The Dbl construction uses the loc Dist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocDist.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/LocDist.lean#L11-L21

import Mathlib
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_7b.hex_ea.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDistE
import Definitions.hex_17.hex_c2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] GlobalTheory.LocalData.complRel

theorem GlobalTheory.ThK.Dbl.locDist : LocDist := by sorry
