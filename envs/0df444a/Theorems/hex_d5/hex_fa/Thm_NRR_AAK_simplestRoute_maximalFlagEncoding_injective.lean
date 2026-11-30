-- Prove2me | Theorems.hex_d5.hex_fa.Thm_NRR_AAK_simplestRoute_maximalFlagEncoding_injective
-- name    : NRR.AAK.simplestRoute_maximalFlagEncoding_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:54:22.882141+00:00
-- url     : https://prove2.me/theorems/d5fa6239-0dd4-5d89-b35e-c51b55e80ebf
-- title:
--   AAK: simplest Route maximal Flag Encoding injective
-- statement:
--   Step 1 is unconditional on the image of the explicit maximal-flag construction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepOne.lean#L331-L335
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/MaximalFlagEncodingStepOne.lean#L331-L335

import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Definitions.hex_66.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepOne
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.AAK

theorem NRR.AAK.simplestRoute_maximalFlagEncoding_injective :
    ∀ {p : Nat} (hp : Nat.Prime p),
      Function.Injective
        (FoxNeuwirthOrderComplex.MaximalFlagCode.toSimplex hp) := by sorry
