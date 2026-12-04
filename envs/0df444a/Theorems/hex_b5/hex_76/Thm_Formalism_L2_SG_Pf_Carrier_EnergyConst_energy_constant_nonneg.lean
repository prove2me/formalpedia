-- Prove2me | Theorems.hex_b5.hex_76.Thm_Formalism_L2_SG_Pf_Carrier_EnergyConst_energy_constant_nonneg
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyConst.energy_constant_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:00:30.32543+00:00
-- url     : https://prove2.me/theorems/b576b092-2f70-566f-bfda-746934260461
-- title:
--   Energy Const: energy constant nonneg
-- statement:
--   The Energy Const construction uses the energy constant nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyConst.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyConst.lean#L55-L64

import Mathlib
import Definitions.hex_62.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPf
import Definitions.hex_af.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyConst
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.Carrier.EnergyConst.energy_constant_nonneg (P : Parts X u u') : 0 ≤ P.Gam0 := by sorry
