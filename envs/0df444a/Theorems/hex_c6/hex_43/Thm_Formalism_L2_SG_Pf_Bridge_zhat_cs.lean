-- Prove2me | Theorems.hex_c6.hex_43.Thm_Formalism_L2_SG_Pf_Bridge_zhat_cs
-- name    : Formalism.L2.SG.Pf.Bridge.zhat_cs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:50:55.341386+00:00
-- url     : https://prove2.me/theorems/c6433b17-ab75-5462-bb06-bea14fa18b2a
-- title:
--   Bridge: zhat cs
-- statement:
--   The Bridge construction uses the zhat cs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L347-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L347-L359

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

theorem Formalism.L2.SG.Pf.Bridge.zhat_cs (hT : TrHyp F Qm Qim c) (hT' : TrHyp F' Qm Qim c) {sc : ℝ} (hsc : sc ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Formalism.QuantumDeterminants.Zhat k r (Qim *ᵥ F.z) (Qim *ᵥ F'.z) (Qim * A * Qm) =
      Matrix.diagonal (fun a => star (lam c sc a)) *
        Formalism.L2.SG.RealObj.Zhat ε (famSc sc F.e F.z) (famSc sc F'.e F'.z) A * Matrix.diagonal (lam c sc) := by sorry
