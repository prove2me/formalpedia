-- Prove2me | Theorems.hex_75.hex_83.Thm_GlobalTheory_LeviIso_Places_placeEquiv_apply
-- name    : GlobalTheory.LeviIso.Places.placeEquiv_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:33:16.499207+00:00
-- url     : https://prove2.me/theorems/7583a599-91d8-5919-9a14-0dee5e4dad0f
-- title:
--   Places: place Equiv apply
-- statement:
--   The Places construction uses the place Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlacesMatchIsomorphicCMInstances.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlacesMatchIsomorphicCMInstances.lean#L12-L17

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlacesMatchIsomorphicCMInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Places

theorem GlobalTheory.LeviIso.Places.placeEquiv_apply (I : AutInst) (v : InfinitePlace I.F) :
    placeEquiv I v = InfinitePlace.mk (I.φ v) := by sorry
