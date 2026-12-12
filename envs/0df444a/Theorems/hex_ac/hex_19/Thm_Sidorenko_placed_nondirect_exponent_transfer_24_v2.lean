-- Prove2me | Theorems.hex_ac.hex_19.Thm_Sidorenko_placed_nondirect_exponent_transfer_24_v2
-- name    : Sidorenko.placed_nondirect_exponent_transfer_24_v2
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T16:35:51.642917+00:00
-- url     : https://prove2.me/theorems/ac19fefc-996d-544b-b91d-087c8addae92
-- title:
--   Sidorenko exponent transfer offset 24 at D>=28
-- statement:
--   For defect parameter $D\ge28$ and positive single-bit weight $d\ge1$, the placed exponent satisfies $-D\cdot d+R\le -D+24$, where $R$ is the placed residual. This is the offset-$24$ transfer of the Sidorenko residual certificate.
-- source:
--   mvp593/math sidorenko/Sidorenko/ResidualBridge.lean theorem Sidorenko.placed_nondirect_exponent_transfer_24 (Apache-2.0). Retargeted v4.37->v4.33.1. Renamed placed_nondirect_exponent_transfer_24_v2 (original name occupied by deprecated Core1-based stub).

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Sidorenko

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem placed_nondirect_exponent_transfer_24_v2
    (basis : Pair → Option (V × V)) (D : Int) (hD : 28 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 24  := by sorry

end

end Sidorenko
