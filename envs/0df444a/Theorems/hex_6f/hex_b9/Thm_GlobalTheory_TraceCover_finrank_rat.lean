-- Prove2me | Theorems.hex_6f.hex_b9.Thm_GlobalTheory_TraceCover_finrank_rat
-- name    : GlobalTheory.TraceCover.finrank_rat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:05.963418+00:00
-- url     : https://prove2.me/theorems/6fb9bcba-11b0-5f2b-ad5e-25d1d0dd7e91
-- title:
--   Trace Cover: finrank rat
-- statement:
--   The Trace Cover construction uses the finrank rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L189-L193

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_27.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransferenceCoverHolds
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeCoveringOfTraceDualLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.TraceCover
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem GlobalTheory.TraceCover.finrank_rat : Module.finrank ℚ (ι → K) =
      2 * (Fintype.card (InfinitePlace K) * Fintype.card ι) := by sorry
