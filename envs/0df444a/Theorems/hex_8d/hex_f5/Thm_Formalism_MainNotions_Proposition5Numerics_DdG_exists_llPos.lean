-- Prove2me | Theorems.hex_8d.hex_f5.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_exists_llPos
-- name    : Formalism.MainNotions.Proposition5Numerics.DdG.exists_llPos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T05:04:23.622649+00:00
-- url     : https://prove2.me/theorems/8df5f5c2-6cea-5009-86a0-38d40763bcce
-- title:
--   Dd G: exists ll Pos
-- statement:
--   The Dd G construction uses the exists ll Pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L144-L150

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)

theorem Formalism.MainNotions.Proposition5Numerics.DdG.exists_llPos (j x : ℤ) (hx : x ∈ Fr.LLset j) :
    ∃ l, l < (Fr.LLset j).card ∧ llPos Fr j l = x := by sorry
