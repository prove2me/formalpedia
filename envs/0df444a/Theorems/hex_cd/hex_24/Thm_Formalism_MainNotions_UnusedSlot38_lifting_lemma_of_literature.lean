-- Prove2me | Theorems.hex_cd.hex_24.Thm_Formalism_MainNotions_UnusedSlot38_lifting_lemma_of_literature
-- name    : Formalism.MainNotions.UnusedSlot38.lifting_lemma_of_literature
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:20:30.539391+00:00
-- url     : https://prove2.me/theorems/cd24267b-33d1-55b7-a91b-d2d162b918ce
-- title:
--   Unused Slot38: lifting lemma of literature
-- statement:
--   The Unused Slot38 construction uses the lifting lemma of literature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/GradedCompletionLemmas.lean#L852-L859
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/GradedCompletionLemmas.lean#L852-L859

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot38
open Formalism.BasicNotions.V1 IsLocalRing MvPowerSeries Filter
open scoped Classical
open MvPowerSeries IsLocalRing Filter

theorem Formalism.MainNotions.UnusedSlot38.lifting_lemma_of_literature {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.VData D} (h : Conclusion5 D V) (P : LiftProb)
    (hL : LitG P) :
    RelativePresentation P ∧ (Split P → (FlagPairsPresentation P ∧ FiniteGroupPresentation P) ∧ TorusPairs P ∧ TorusPairsMultiplierVariant P) := by sorry
