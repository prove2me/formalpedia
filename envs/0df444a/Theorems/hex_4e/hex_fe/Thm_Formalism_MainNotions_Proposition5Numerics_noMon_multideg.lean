-- Prove2me | Theorems.hex_4e.hex_fe.Thm_Formalism_MainNotions_Proposition5Numerics_noMon_multideg
-- name    : Formalism.MainNotions.Proposition5Numerics.noMon_multideg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:09:22.34703+00:00
-- url     : https://prove2.me/theorems/4efee19e-834b-533f-97d9-cbacf6c9c356
-- title:
--   Proposition5 Numerics: no Mon multideg
-- statement:
--   The Proposition5 Numerics construction uses the no Mon multideg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L193-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L193-L194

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

theorem Formalism.MainNotions.Proposition5Numerics.noMon_multideg (mo : TV n' (m + 1) →₀ ℕ) (x : TL J nL r) :
    multideg (noMon Fr p hk nL mo) x = ∑ b : Fin K, mo (noVar Fr hk nL x b) / lowP Fr p x := by sorry
