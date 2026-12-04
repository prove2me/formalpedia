-- Prove2me | Theorems.hex_91.hex_7d.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_bc_prod
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyCV.bc_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:10.735151+00:00
-- url     : https://prove2.me/theorems/917d6313-73be-5272-bbf0-beb733a28b5a
-- title:
--   Energy CV: bc prod
-- statement:
--   The Energy CV construction uses the bc prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L68-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L68-L84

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

theorem Formalism.L2.SG.Pf.Carrier.EnergyCV.bc_prod (k : ℕ) (hk : 1 ≤ k) (lam : Fin r → ℝ) (hlam : ∀ a, 0 < lam a) (c : Fin (r + 1) → ℂ) :
    ∏ a : Fin r, ‖(phiC lam c).1 a‖ ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2)) =
      (∏ a : Fin r, lam a ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 2))) *
        (((∏ i ∈ Finset.range r, xN c i) ^ 2) ^ (k - 1) * ∏ i ∈ Finset.range r, (xN c i ^ 4) ^ (r - i)) := by sorry
