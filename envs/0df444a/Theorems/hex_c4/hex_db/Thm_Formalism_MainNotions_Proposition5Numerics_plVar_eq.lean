-- Prove2me | Theorems.hex_c4.hex_db.Thm_Formalism_MainNotions_Proposition5Numerics_plVar_eq
-- name    : Formalism.MainNotions.Proposition5Numerics.plVar_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:40:51.491567+00:00
-- url     : https://prove2.me/theorems/c4db1d8e-867a-51c5-8c2e-cca2ba109ef4
-- title:
--   Proposition5 Numerics: pl Var eq
-- statement:
--   The Proposition5 Numerics construction uses the pl Var eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L64-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/NoMonMultideg.lean#L64-L64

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

theorem Formalism.MainNotions.Proposition5Numerics.plVar_eq (x : TL J nL r) (a : Fin r) : plVar Fr hk nL x a = tvar Fr hk nL (x, Fin.castAdd K a) := by sorry
