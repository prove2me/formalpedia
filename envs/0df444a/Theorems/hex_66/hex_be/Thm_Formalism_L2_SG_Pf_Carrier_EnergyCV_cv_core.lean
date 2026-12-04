-- Prove2me | Theorems.hex_66.hex_be.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_cv_core
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyCV.cv_core
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:02.779491+00:00
-- url     : https://prove2.me/theorems/66be72aa-8f3e-5fb5-8af4-8aa46db7a6ab
-- title:
--   Energy CV: cv core
-- statement:
--   The Energy CV construction uses the cv core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L296-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyCV.lean#L296-L316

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

theorem Formalism.L2.SG.Pf.Carrier.EnergyCV.cv_core {r : ℕ} (k : ℕ) (hk : 1 ≤ k) (T T' : ℝ) (lam : Fin r → ℝ) (hlam : ∀ a, 0 < lam a)
    (F : (Fin r → ℂ) × ℂ → ℝ) :
    ∫⁻ c in GoodC (r := r) T T',
        ENNReal.ofReal (Gv T T' (Matrix.diagonal c) ^ (k - 1) * JacV (Matrix.diagonal c) * F (phiC lam c))
        ∂(dcC (r := r)) =
      ENNReal.ofReal (2 ^ (r + 1) * ∏ a : Fin r, (lam a ^ (2 * (Formalism.QuantumDeterminants.Mdim k r a - 1)))⁻¹) *
        ∫⁻ q, ENNReal.ofReal (Formalism.QuantumDeterminants.bcWeight k r T T' q * F q) := by sorry
