-- Prove2me | Theorems.hex_8a.hex_36.Thm_Formalism_L2_SG_Pf_Bridge_hJ_fd_Q
-- name    : Formalism.L2.SG.Pf.Bridge.hJ_fd_Q
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:33.798981+00:00
-- url     : https://prove2.me/theorems/8a361c49-6d3e-5b11-942f-bf20630dcac0
-- title:
--   Bridge: h J fd Q
-- statement:
--   The Bridge construction uses the h J fd Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeRel.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeRel.lean#L27-L31

import Mathlib
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Definitions.hex_8e.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeRel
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
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}

theorem Formalism.L2.SG.Pf.Bridge.hJ_fd_Q (hT : TrHyp F Qm Qim c) (a : Fin r) (v : Fin (2 * r + k + 1) → ℂ) :
    hJ ε (F.fd a) (Qm *ᵥ v) = c a * v (Formalism.QuantumDeterminants.eI k r a) := by sorry
