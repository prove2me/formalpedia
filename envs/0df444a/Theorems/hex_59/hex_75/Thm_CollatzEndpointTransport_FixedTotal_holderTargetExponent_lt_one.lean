-- Prove2me | Theorems.hex_59.hex_75.Thm_CollatzEndpointTransport_FixedTotal_holderTargetExponent_lt_one
-- name    : CollatzEndpointTransport.FixedTotal.holderTargetExponent_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:53:09.629502+00:00
-- url     : https://prove2.me/theorems/5975f4ac-c4bf-457d-9796-c331aa8af4cc
-- title:
--   Fixed Total: holder Target Exponent lt one
-- statement:
--   The Fixed Total construction uses the holder Target Exponent lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/RefinedArbitraryTargetEndpointTransport.lean#L40-L45
-- source:
--   https://github.com/shaikidris/CollatzEndpointTransport-Palomar/blob/9505e8fd59f2b49a2dad269436766319c57b4012/CollatzEndpointTransport/Linear/RefinedArbitraryTargetEndpointTransport.lean#L40-L45

import Definitions.hex_4a.hex_ae.Def_CollatzEndpointTransport_Linear_RefinedCentralRenyiMomentTransport
import Definitions.hex_e1.hex_c8.Def_CollatzEndpointTransport_Linear_SharpCentralRenyiPullback
import Definitions.hex_e3.hex_3e.Def_CollatzEndpointTransport_Linear_RefinedArbitraryTargetEndpointTransport
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open scoped Real
noncomputable section

theorem CollatzEndpointTransport.FixedTotal.holderTargetExponent_lt_one
    {theta : ℝ} (htheta : 0 < theta) :
    holderTargetExponent theta < 1 := by sorry
