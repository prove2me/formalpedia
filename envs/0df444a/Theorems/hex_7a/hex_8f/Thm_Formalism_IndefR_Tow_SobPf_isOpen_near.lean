-- Prove2me | Theorems.hex_7a.hex_8f.Thm_Formalism_IndefR_Tow_SobPf_isOpen_near
-- name    : Formalism.IndefR.Tow.SobPf.isOpen_near
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:34:51.564103+00:00
-- url     : https://prove2.me/theorems/7a8fc503-7d08-596c-9a1b-f938cfc119fd
-- title:
--   Sob Pf: is Open near
-- statement:
--   The Sob Pf construction uses the is Open near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfBdd.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfBdd.lean#L114-L119

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_96.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.Theta Formalism.IndefR.Datum Matrix Filter Topology
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf

theorem Formalism.IndefR.Tow.SobPf.isOpen_near {n : ℕ} (δ : ℝ) (f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : Continuous f) :
    IsOpen {k | ∀ i j, ‖f k i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ < δ} := by sorry
