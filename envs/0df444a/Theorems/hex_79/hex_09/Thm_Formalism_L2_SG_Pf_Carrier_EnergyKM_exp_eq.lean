-- Prove2me | Theorems.hex_79.hex_09.Thm_Formalism_L2_SG_Pf_Carrier_EnergyKM_exp_eq
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyKM.exp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:54.443903+00:00
-- url     : https://prove2.me/theorems/7909a11c-bf04-5390-9269-ef7650f4441f
-- title:
--   Energy KM: exp eq
-- statement:
--   The Energy KM construction uses the exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyKM.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyKM.lean#L73-L88

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_99.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyKM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.Pf.Carrier
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyKM

theorem Formalism.L2.SG.Pf.Carrier.EnergyKM.exp_eq (r k : ℕ) (hk : 1 ≤ k) :
    (r + 1) + ∑ a : Fin r, 4 * (r - a.val) * (2 * (r - a.val) + k) =
      2 * r * (r + 1) * (k - 1) + (r + 1) * (8 * r ^ 2 + 10 * r + 3) / 3 := by sorry
