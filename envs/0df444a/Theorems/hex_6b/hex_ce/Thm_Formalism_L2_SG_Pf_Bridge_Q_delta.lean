-- Prove2me | Theorems.hex_6b.hex_ce.Thm_Formalism_L2_SG_Pf_Bridge_Q_delta
-- name    : Formalism.L2.SG.Pf.Bridge.Q_delta
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:10:11.582529+00:00
-- url     : https://prove2.me/theorems/6bceaaa8-9129-5fba-9990-3d7790fb70b1
-- title:
--   Bridge: Q delta
-- statement:
--   The Bridge construction uses the Q delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L343-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L343-L345

import Mathlib
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
import Definitions.hex_c7.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgePlace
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F F' : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}

theorem Formalism.L2.SG.Pf.Bridge.Q_delta (hT : TrHyp F Qm Qim c) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin (2 * r + k + 1) → ℂ) :
    Qm *ᵥ ((Qim * A * Qm) *ᵥ x) = A *ᵥ (Qm *ᵥ x) := by sorry
