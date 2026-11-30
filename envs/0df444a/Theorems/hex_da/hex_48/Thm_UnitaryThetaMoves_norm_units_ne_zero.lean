-- Prove2me | Theorems.hex_da.hex_48.Thm_UnitaryThetaMoves_norm_units_ne_zero
-- name    : UnitaryThetaMoves.norm_units_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:24.12492+00:00
-- url     : https://prove2.me/theorems/da480a72-b2c1-5c12-ae9d-7976faa4c606
-- title:
--   Unitary Theta Moves: norm units ne zero
-- statement:
--   The Unitary Theta Moves construction uses the norm units ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/DeterminantCokernelCount/CokernelIndexFactors/ThirdMomentLaw.lean#L18-L18

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]

theorem UnitaryThetaMoves.norm_units_ne_zero (x : Cˣ) : ‖(x : C)‖ ≠ 0 := by sorry
