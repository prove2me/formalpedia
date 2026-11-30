-- Prove2me | Theorems.hex_77.hex_b3.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_div_unique
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.div_unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:04.715386+00:00
-- url     : https://prove2.me/theorems/77b3acf6-545e-5bdc-9cfe-96ef3e226940
-- title:
--   Local Length Bound: div unique
-- statement:
--   The Local Length Bound construction uses the div unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L27-L44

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

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.div_unique {m : ℤ} {d d' : ℤ → V} (hd : LB m d) (hd' : LB m d') (u : PowerSeries LL)
    (hu : constantCoeff u ≠ 0) (K : ℕ) (h : smulS ((X * u) ^ K) d = smulS ((X * u) ^ K) d') :
    d = d' := by sorry
