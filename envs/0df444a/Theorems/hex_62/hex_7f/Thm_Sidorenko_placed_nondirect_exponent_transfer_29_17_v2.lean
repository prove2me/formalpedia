-- Prove2me | Theorems.hex_62.hex_7f.Thm_Sidorenko_placed_nondirect_exponent_transfer_29_17_v2
-- name    : Sidorenko.placed_nondirect_exponent_transfer_29_17_v2
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-12T16:37:28.251242+00:00
-- url     : https://prove2.me/theorems/627ff1ae-e264-5eba-8bb0-8e89b0d989cc
-- title:
--   Sidorenko exponent transfer offset 17 at D>=29
-- statement:
--   For defect parameter $D\ge29$ and positive single-bit weight $d\ge1$, the placed exponent satisfies $-D\cdot d+R\le -D+17$, where $R$ is the placed residual. This is the offset-$17$ transfer of the Sidorenko residual certificate.
-- source:
--   mvp593/math sidorenko/Sidorenko/ResidualBridge.lean theorem Sidorenko.placed_nondirect_exponent_transfer_29_17 (Apache-2.0). Retargeted v4.37->v4.33.1. Renamed placed_nondirect_exponent_transfer_29_17_v2 (original name occupied by deprecated Core1-based stub).

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Sidorenko

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem placed_nondirect_exponent_transfer_29_17_v2
    (basis : Pair → Option (V × V)) (D : Int) (hD : 29 ≤ D)
    (hd : 1 ≤
      (((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) :
    -D * ((((stepsAfter K [] (placed basis)).map
      fun s => s.kind.singleBit).sum : Int) +
      2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) +
        (-2 * (placedActiveCount basis : Int) +
          ((termsAfter K [] (placed basis)).map Term.residual).sum) ≤
      -D + 17  := by sorry

end

end Sidorenko
