-- Prove2me | Theorems.hex_81.hex_5b.Thm_Formalism_L2_SG_Pf_Bridge_trunc_sum
-- name    : Formalism.L2.SG.Pf.Bridge.trunc_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:33:57.460229+00:00
-- url     : https://prove2.me/theorems/815b41f2-5ba1-5d68-b3ad-da6aae8fae04
-- title:
--   Bridge: trunc sum
-- statement:
--   The Bridge construction uses the trunc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L127-L131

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
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} (F : PtRepPf.Fr ε r k)
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}

theorem Formalism.L2.SG.Pf.Bridge.trunc_sum {ι : Type*} (s : Finset ι) (v : ι → Fin (2 * r + k + 1) → ℂ) :
    trunc (∑ i ∈ s, v i) = ∑ i ∈ s, trunc (v i) := by sorry
