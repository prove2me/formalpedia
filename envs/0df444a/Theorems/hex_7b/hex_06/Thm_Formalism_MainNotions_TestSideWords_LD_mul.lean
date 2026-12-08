-- Prove2me | Theorems.hex_7b.hex_06.Thm_Formalism_MainNotions_TestSideWords_LD_mul
-- name    : Formalism.MainNotions.TestSideWords.LD_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:17:42.577039+00:00
-- url     : https://prove2.me/theorems/7b06d310-cdf9-555d-b994-505dd6cb4e38
-- title:
--   Test Side Words: LD mul
-- statement:
--   The Test Side Words construction uses the LD mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L94-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L94-L98

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_3a.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TransportMon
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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.PlaneGramData Formalism.MainNotions.Pf14
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)

theorem Formalism.MainNotions.TestSideWords.LD_mul {R : Type*} [CommSemiring R] {P Q : MvPolynomial (TV n' (m + 1)) R} (hP : LD Fr p hk nL P)
    (hQ : LD Fr p hk nL Q) : LD Fr p hk nL (P * Q) := by sorry
