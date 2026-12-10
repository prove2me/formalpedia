-- Prove2me | Theorems.hex_d3.hex_c3.Thm_Formalism_MainNotions_Proposition5Numerics_plMon_multideg
-- name    : Formalism.MainNotions.Proposition5Numerics.plMon_multideg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:15:08.018422+00:00
-- url     : https://prove2.me/theorems/d3c3cb71-efba-5b9a-a8cf-bfe52bb56ddb
-- title:
--   Proposition5 Numerics: pl Mon multideg
-- statement:
--   The Proposition5 Numerics construction uses the pl Mon multideg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L190-L191

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ec.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_NoMonMultideg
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
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
variable {Fr p hk nL}

theorem Formalism.MainNotions.Proposition5Numerics.plMon_multideg (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) :
    multideg (plMon Fr p hk nL mo) x = ∑ a : Fin r, mo (plVar Fr hk nL x a) / lowP Fr p x := by sorry
