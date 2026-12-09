-- Prove2me | Theorems.hex_5e.hex_18.Thm_Formalism_MainNotions_TestSideWords_symP_eq_sum
-- name    : Formalism.MainNotions.TestSideWords.symP_eq_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T18:08:08.707852+00:00
-- url     : https://prove2.me/theorems/5e18119b-dbdd-5989-bf6e-a4f592b855ef
-- title:
--   Test Side Words: sym P eq sum
-- statement:
--   The Test Side Words construction uses the sym P eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aMonomial.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Lemma5aMonomial.lean#L11-L24

import Definitions.hex_eb.hex_49.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemRed
import Definitions.hex_61.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.symP_eq_sum (p : ℕ) {n' m r K : ℕ} [NeZero n'] (O : Type) [CommRing O] [IsDomain O] (hk : m + 1 = r + K)
    (hrk : r ≤ m + 1) (F : Frames n' r) (c' Q : ℕ) (P : RRing O n' (r + K)) :
    symP p O hk hrk F c' Q P = ∑ ga ∈ (SPR O p F hrk c' Q).support,
      algebraMap O (KK O) ((SPR O p F hrk c' Q).coeff ga) •
        MvPolynomial.map (algebraMap O (KK O)) (rename (castV hk) P * monomial ga 1) := by sorry
