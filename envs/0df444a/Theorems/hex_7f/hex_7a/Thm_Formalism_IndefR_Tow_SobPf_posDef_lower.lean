-- Prove2me | Theorems.hex_7f.hex_7a.Thm_Formalism_IndefR_Tow_SobPf_posDef_lower
-- name    : Formalism.IndefR.Tow.SobPf.posDef_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:00:24.999355+00:00
-- url     : https://prove2.me/theorems/7f7a8f9b-99f9-567e-ac49-f67bd76c788a
-- title:
--   Sob Pf: pos Def lower
-- statement:
--   The Sob Pf construction uses the pos Def lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfK.lean#L28-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfK.lean#L28-L67

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.posDef_lower (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) :
    ∃ c > (0 : ℝ), ∀ x : Fin n → ℂ, c * ‖x‖ ^ 2 ≤ (star x ⬝ᵥ A *ᵥ x).re := by sorry
