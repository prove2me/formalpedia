-- Prove2me | Theorems.hex_52.hex_7d.Thm_Formalism_L2_SG_Pf_Carrier_pins_carrierOf
-- name    : Formalism.L2.SG.Pf.Carrier.pins_carrierOf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:29:51.496582+00:00
-- url     : https://prove2.me/theorems/527de521-9955-5ff4-9011-564b5c5ce102
-- title:
--   Carrier: pins carrier Of
-- statement:
--   The Carrier construction uses the pins carrier Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierOf.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierOf.lean#L114-L117

import Mathlib
import Definitions.hex_7e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergy
import Definitions.hex_39.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierOf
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
attribute [instance] CarrierIn.pN CarrierIn.pI CarrierIn.qN CarrierIn.qI CarrierIn.pF CarrierIn.qF
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.Carrier.pins_carrierOf (I : CarrierIn X u u') (Mo : ModelsFor (sOf I))
    (hr : I.G.r = D.R.rS) (hk : I.G.k = D.R.k) (hg1 : I.G.g1 = D.host.g 0) (hg2 : I.G.g2 = D.host.g 1)
    (hf : I.nf = D.R.f) : (CarrierOf I Mo).Pins I.CA I.G I.de I.de' I.l := by sorry
