-- Prove2me | Theorems.hex_bc.hex_e4.Thm_Formalism_L2_SG_Pf_Bridge_adj_M
-- name    : Formalism.L2.SG.Pf.Bridge.adj_M
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:00.898482+00:00
-- url     : https://prove2.me/theorems/bce41f84-9189-5fec-9b2f-7cefebb684ab
-- title:
--   Bridge: adj M
-- statement:
--   The Bridge construction uses the adj M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L381-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgePlace.lean#L381-L384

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

theorem Formalism.L2.SG.Pf.Bridge.adj_M {m : ℕ} (s l : Fin m → ℂ) (hs : ∀ i, s i ≠ 0) (hl : ∀ i, l i ≠ 0) (Z : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.diagonal s * Z * Matrix.diagonal l).adjugate =
      Matrix.diagonal (fun i => (∏ j, l j) / l i) * Z.adjugate * Matrix.diagonal (fun i => (∏ j, s j) / s i) := by sorry
