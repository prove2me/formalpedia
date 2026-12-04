-- Prove2me | Theorems.hex_be.hex_1f.Thm_Formalism_L2_SG_Pf_CarrierBase_single_dot
-- name    : Formalism.L2.SG.Pf.CarrierBase.single_dot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:27.559225+00:00
-- url     : https://prove2.me/theorems/be1fe792-6d04-5cd5-b3ae-a9851e3481be
-- title:
--   Carrier Base: single dot
-- statement:
--   The Carrier Base construction uses the single dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L125-L128

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ}

theorem Formalism.L2.SG.Pf.CarrierBase.single_dot (A : Matrix (Fin n) (Fin n) ℂ) (p q : Fin n) :
    star (Pi.single p (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (A *ᵥ (Pi.single q (1 : ℂ) : Fin n → ℂ)) = A p q := by sorry
