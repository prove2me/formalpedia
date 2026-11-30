-- Prove2me | Theorems.hex_91.hex_a3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_exists
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.div_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:51:57.614858+00:00
-- url     : https://prove2.me/theorems/91a3c9d4-f9c3-58cf-acca-ce681f950be5
-- title:
--   Local Length Bound: div exists
-- statement:
--   The Local Length Bound construction uses the div exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L15-L25

import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
import Definitions.hex_21.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_CmpOfMemX
import Definitions.hex_e5.hex_04.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExpPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.div_exists {m : ℤ} {e : ℤ → V} (he : LB m e) (u : PowerSeries LL)
    (hu : constantCoeff u ≠ 0) (K : ℕ) :
    ∃ d : ℤ → V, LB (m - K) d ∧ smulS ((X * u) ^ K) d = e := by sorry
