-- Prove2me | Theorems.hex_75.hex_4c.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_jac_diag
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyCV.jac_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:32:53.438861+00:00
-- url     : https://prove2.me/theorems/754c76bc-e5ea-5683-a194-4fb6cd227d4b
-- title:
--   Energy CV: jac diag
-- statement:
--   The Energy CV construction uses the jac diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L56-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L56-L63

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.Carrier.EnergyCV.jac_diag (c : Fin (r + 1) → ℂ) :
    JacV (Matrix.diagonal c) = ∏ i ∈ Finset.range r, (xN c i ^ 4) ^ (r - i) := by sorry
