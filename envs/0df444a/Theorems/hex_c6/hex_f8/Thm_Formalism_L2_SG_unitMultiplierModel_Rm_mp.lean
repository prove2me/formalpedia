-- Prove2me | Theorems.hex_c6.hex_f8.Thm_Formalism_L2_SG_unitMultiplierModel_Rm_mp
-- name    : Formalism.L2.SG.unitMultiplierModel.Rm_mp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:22:19.045474+00:00
-- url     : https://prove2.me/theorems/c6f8ee52-17e8-5290-b92a-19b74e545904
-- title:
--   unit Multiplier Model: Rm mp
-- statement:
--   The unit Multiplier Model construction uses the Rm mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelFourth.lean#L26-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelFourth.lean#L26-L50

import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelThird
import Definitions.hex_da.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.unitMultiplierModel
open Formalism.MainNotions.BigCellDensity Formalism.FourierDecayAlt.P.Dx2.Rad Formalism.L2.SG.monomialWeightModel
variable {r : ℕ} (pN : Formalism.MainNotions.S.Point ℂ (r + 1))
local notation "W" => wPt pN
variable (d : Fin (r + 1) → ℂ)

theorem Formalism.L2.SG.unitMultiplierModel.Rm_mp (hd : ∀ a, d a ≠ 0) (hdm : ∀ q : Formalism.FourierDecayAlt.C2.Lstidx W, ‖d (W q.1.1)‖ = ‖d (W q.1.2)‖) :
    MeasurePreserving (Rm pN d) volume volume := by sorry
