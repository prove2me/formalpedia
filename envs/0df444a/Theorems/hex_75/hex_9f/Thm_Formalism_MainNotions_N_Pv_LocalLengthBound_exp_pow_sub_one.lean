-- Prove2me | Theorems.hex_75.hex_9f.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_exp_pow_sub_one
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.exp_pow_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:52:37.653055+00:00
-- url     : https://prove2.me/theorems/759f4ce8-97f3-50f5-989f-6ead8a0b8ed5
-- title:
--   Local Length Bound: exp pow sub one
-- statement:
--   The Local Length Bound construction uses the exp pow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L52-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/ExpPowSubOne.lean#L52-L74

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
variable {LL : Type} [Field LL]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.exp_pow_sub_one (E : PowerSeries LL) (h0 : constantCoeff E = 1)
    (hd : PowerSeries.derivative LL E = E) (p : ℕ) :
    ∃ w : PowerSeries LL, E ^ p - 1 = X * w ∧ constantCoeff w = (p : LL) := by sorry
