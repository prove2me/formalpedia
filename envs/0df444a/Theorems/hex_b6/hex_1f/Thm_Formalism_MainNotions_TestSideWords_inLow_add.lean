-- Prove2me | Theorems.hex_b6.hex_1f.Thm_Formalism_MainNotions_TestSideWords_inLow_add
-- name    : Formalism.MainNotions.TestSideWords.inLow_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:17:36.011743+00:00
-- url     : https://prove2.me/theorems/b61f9a98-17e8-59a6-9afc-14fac9522aba
-- title:
--   Test Side Words: in Low add
-- statement:
--   The Test Side Words construction uses the in Low add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/TransportMon.lean#L17-L28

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

theorem Formalism.MainNotions.TestSideWords.inLow_add (rho : TL J nL r × Fin (r + K) → ℕ) (mo₁ mo₂ : TV n' (m + 1) →₀ ℕ)
    (h : LowDiv Fr p hk nL mo₂) : InLow Fr p hk nL rho (mo₁ + mo₂) ↔ InLow Fr p hk nL rho mo₁ := by sorry
