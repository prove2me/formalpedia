-- Prove2me | Theorems.hex_c8.hex_de.Thm_GlobalTheory_TraceCover_eq_zero_of_sum_re_lin
-- name    : GlobalTheory.TraceCover.eq_zero_of_sum_re_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:47:49.736121+00:00
-- url     : https://prove2.me/theorems/c8de7f49-9fde-5436-900a-e61555417eb1
-- title:
--   Trace Cover: eq zero of sum re lin
-- statement:
--   The Trace Cover construction uses the eq zero of sum re lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L39-L55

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

theorem GlobalTheory.TraceCover.eq_zero_of_sum_re_lin {ι : Type} [Fintype ι] (g : InfinitePlace K → ((ι → ℂ) →ₗ[ℂ] ℂ))
    (h : ∀ y : ι → K, ∑ w, (g w (fun j => w.embedding (y j))).re = 0) (w : InfinitePlace K) :
    g w = 0 := by sorry
