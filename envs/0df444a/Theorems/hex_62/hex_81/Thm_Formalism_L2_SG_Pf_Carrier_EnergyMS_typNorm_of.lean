-- Prove2me | Theorems.hex_62.hex_81.Thm_Formalism_L2_SG_Pf_Carrier_EnergyMS_typNorm_of
-- name    : Formalism.L2.SG.Pf.Carrier.EnergyMS.typNorm_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:40:55.751654+00:00
-- url     : https://prove2.me/theorems/62815084-7de3-5096-93db-413dcb2f2c21
-- title:
--   Energy MS: typ Norm of
-- statement:
--   The Energy MS construction uses the typ Norm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyMSLeaf.lean#L20-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierEnergyMSLeaf.lean#L20-L44

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_2f.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMSLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain Function
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyMS
open Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.SG.Pf.Carrier.EnergyMS.typNorm_of (hG : StepGSplit) (hC : TypCount) : TypNorm := by sorry
