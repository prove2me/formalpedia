-- Prove2me | Theorems.hex_91.hex_07.Thm_Formalism_L2_SG_Pf_Carrier_vIndepAt_of
-- name    : Formalism.L2.SG.Pf.Carrier.vIndepAt_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:26.516881+00:00
-- url     : https://prove2.me/theorems/91070dd9-ee3f-580a-bc53-ff8dada8e644
-- title:
--   Carrier: v Indep At of
-- statement:
--   The Carrier construction uses the v Indep At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeVIndep.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BridgeVIndep.lean#L54-L61

import Mathlib
import Definitions.hex_d8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJoint
import Definitions.hex_62.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeVIndep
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
variable (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.Carrier.vIndepAt_of {X} {u u'} (P : Parts X u u') (sc : ℝ) (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k)
    (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (hJT : P.JointTensor sc i0 i0' νq) : VIndepAt X u u' sc i0 i0' νq := by sorry
