-- Prove2me | Theorems.hex_95.hex_af.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_Ser_smulS_inv
-- name    : Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:35:48.692859+00:00
-- url     : https://prove2.me/theorems/95af2c86-33d2-471a-ad4c-0175d1828b01
-- title:
--   Ser: smul S inv
-- statement:
--   The Ser construction uses the smul S inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L174-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QuotientImageDivisibility/SmulSAddLeft.lean#L174-L182

import Mathlib
import Definitions.hex_81.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSAddLeft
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]

theorem Formalism.MainNotions.N.Pv.LocalLengthBound.Ser.smulS_inv {m : ℤ} {f : ℤ → V} (hf : LB m f) (u : PowerSeries LL)
    (hu : PowerSeries.constantCoeff u ≠ 0) : smulS u⁻¹ (smulS u f) = f := by sorry
