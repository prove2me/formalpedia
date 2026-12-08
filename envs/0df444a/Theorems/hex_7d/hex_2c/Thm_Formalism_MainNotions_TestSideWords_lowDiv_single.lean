-- Prove2me | Theorems.hex_7d.hex_2c.Thm_Formalism_MainNotions_TestSideWords_lowDiv_single
-- name    : Formalism.MainNotions.TestSideWords.lowDiv_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:17:35.245242+00:00
-- url     : https://prove2.me/theorems/7d2c8ad6-64b0-5733-bae6-7a3d462fc8dc
-- title:
--   Test Side Words: low Div single
-- statement:
--   The Test Side Words construction uses the low Div single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L58-L71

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

theorem Formalism.MainNotions.TestSideWords.lowDiv_single (v : TV n' (m + 1)) (N : ℕ)
    (h : ∀ x' : TL J nL r, (∃ a, plVar Fr hk nL x' a = v) ∨ (∃ b, noVar Fr hk nL x' b = v) → lowP Fr p x' ∣ N) :
    LowDiv Fr p hk nL (Finsupp.single v N) := by sorry
