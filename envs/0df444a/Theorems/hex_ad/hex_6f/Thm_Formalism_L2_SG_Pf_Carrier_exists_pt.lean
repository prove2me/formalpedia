-- Prove2me | Theorems.hex_ad.hex_6f.Thm_Formalism_L2_SG_Pf_Carrier_exists_pt
-- name    : Formalism.L2.SG.Pf.Carrier.exists_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:47:22.088646+00:00
-- url     : https://prove2.me/theorems/ad6fb125-69de-5a47-9d1a-7b2be9776bb5
-- title:
--   Carrier: exists pt
-- statement:
--   The Carrier construction uses the exists pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeVIndep.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeVIndep.lean#L23-L37

import Mathlib
import Definitions.hex_d8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJoint
import Definitions.hex_62.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeVIndep
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier
open Formalism.L2.SG.RealObj Formalism.L2.SG.DataInst
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7}

theorem Formalism.L2.SG.Pf.Carrier.exists_pt (w : Point D.host.E (D.R.rS + 1)) :
    ∃ p : Formalism.FourierDecayAlt.TB.Pt D.host.E, ptOfL (D := D) (D.R.rS + 1) p = some w := by sorry
