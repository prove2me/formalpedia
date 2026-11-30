-- Prove2me | Theorems.hex_6a.hex_be.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_Conv_conv_lead
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_lead
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:08:52.382272+00:00
-- url     : https://prove2.me/theorems/6abec9aa-014a-4483-a640-493b46157358
-- title:
--   Conv: conv lead
-- statement:
--   The Conv construction uses the conv lead property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConvEqSum.lean#L22-L31

import Mathlib
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_lead (g : PowerSeries L) (f : ℤ → M) (m : ℤ) (hf : ∀ k < m, f k = 0) (e : ℕ)
    (hg : ∀ j < e, PowerSeries.coeff j g = 0) :
    conv g f (m + e) = PowerSeries.coeff e g • f m := by sorry
