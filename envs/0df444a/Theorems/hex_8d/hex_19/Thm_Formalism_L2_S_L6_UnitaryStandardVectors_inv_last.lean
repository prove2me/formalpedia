-- Prove2me | Theorems.hex_8d.hex_19.Thm_Formalism_L2_S_L6_UnitaryStandardVectors_inv_last
-- name    : Formalism.L2.S.L6.UnitaryStandardVectors.inv_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:38:30.504372+00:00
-- url     : https://prove2.me/theorems/8d19d4bf-92d7-59f9-8ad5-8041762d933b
-- title:
--   Unitary Standard Vectors: inv last
-- statement:
--   The Unitary Standard Vectors construction uses the inv last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/InvLast.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/InvLast.lean#L16-L27

import Mathlib
import Definitions.hex_9e.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PtParAnti
import Definitions.hex_77.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_InvLast
import Theorems.hex_16.hex_0f.Thm_Formalism_FourierDecayAlt_P_A5x2_inv_last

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
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.L6 Formalism.L2.S.L6.UnitaryStandardVectors
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.Carrier.JointQuot
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.S.L6.UnitaryStandardVectors.inv_last {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Z⁻¹ (Fin.last r) (Fin.last r) = Ring.inverse (Formalism.L2.SG.RealObj.Dl Z (r + 1)) * Formalism.L2.SG.RealObj.Dl Z r := by sorry
