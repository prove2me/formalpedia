-- Prove2me | Theorems.hex_90.hex_d9.Thm_Formalism_MainNotions_TestSideWords_plMon_add
-- name    : Formalism.MainNotions.TestSideWords.plMon_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:20:30.177381+00:00
-- url     : https://prove2.me/theorems/90d9dde3-f07d-5a3b-80fb-041a186b2aee
-- title:
--   Test Side Words: pl Mon add
-- statement:
--   The Test Side Words construction uses the pl Mon add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L32-L37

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

theorem Formalism.MainNotions.TestSideWords.plMon_add (hp : 0 < p) (mo₁ mo₂ : TV n' (m + 1) →₀ ℕ) (h : LowDiv Fr p hk nL mo₂) :
    plMon Fr p hk nL (mo₁ + mo₂) = plMon Fr p hk nL mo₁ + plMon Fr p hk nL mo₂ := by sorry
