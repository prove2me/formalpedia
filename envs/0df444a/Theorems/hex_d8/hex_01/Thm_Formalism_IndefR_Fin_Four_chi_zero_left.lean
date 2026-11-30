-- Prove2me | Theorems.hex_d8.hex_01.Thm_Formalism_IndefR_Fin_Four_chi_zero_left
-- name    : Formalism.IndefR.Fin.Four.chi_zero_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:30:16.441419+00:00
-- url     : https://prove2.me/theorems/d8013ad0-92c5-4e9f-b246-01878e58d7a0
-- title:
--   Four: chi zero left
-- statement:
--   The Four construction uses the chi zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FourModel.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/FourModel.lean#L39-L42

import Definitions.hex_af.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulSubMulLe
import Definitions.hex_1b.hex_c3.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Four
variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] [Module ℂ V]
variable {χ : W → W → ℂ} (hχl : ∀ t t' y, χ (t + t') y = χ t y * χ t' y)
  (hχr : ∀ t y y', χ t (y + y') = χ t y * χ t y') (hχ0 : ∀ t y, χ t y ≠ 0)
include hχl hχ0

theorem Formalism.IndefR.Fin.Four.chi_zero_left (y : W) : χ 0 y = 1 := by sorry
