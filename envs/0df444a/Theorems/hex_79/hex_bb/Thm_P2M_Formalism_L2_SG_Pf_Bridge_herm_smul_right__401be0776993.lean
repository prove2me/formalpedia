-- Prove2me | Theorems.hex_79.hex_bb.Thm_P2M_Formalism_L2_SG_Pf_Bridge_herm_smul_right__401be0776993
-- name    : P2M_Formalism_L2_SG_Pf_Bridge_herm_smul_right__401be0776993
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:38.365517+00:00
-- url     : https://prove2.me/theorems/79bb8948-f13f-59aa-9ea9-3c082e41fdc2
-- title:
--   P2 M Formalism L2 SG Pf Bridge herm smul right  401be0776993: P2 M Formalism L2 SG Pf Bridge herm smul right  401be0776993
-- statement:
--   The P2 M Formalism L2 SG Pf Bridge herm smul right  401be0776993 construction uses the P2 M Formalism L2 SG Pf Bridge herm smul right  401be0776993 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeRel.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeRel.lean#L22-L25

import Mathlib
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Definitions.hex_8e.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeRel
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0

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

theorem P2M_Formalism_L2_SG_Pf_Bridge_herm_smul_right__401be0776993 (H : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (v w : Fin (2 * r + k + 1) → ℂ)
    (s : ℂ) : Formalism.QuantumDeterminants.herm H v (s • w) = star s * Formalism.QuantumDeterminants.herm H v w := by sorry

alias «Formalism».«L2».«SG».«Pf».«Bridge».«herm_smul_right'» := P2M_Formalism_L2_SG_Pf_Bridge_herm_smul_right__401be0776993
