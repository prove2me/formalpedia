-- Prove2me | Theorems.hex_bf.hex_ec.Thm_QEC_Coding_FiberBundle_horizontal_or_vertical_weight_of_normalized_horizontal_minimal
-- name    : QEC.Coding.FiberBundle.horizontal_or_vertical_weight_of_normalized_horizontal_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:32:26.075327+00:00
-- url     : https://prove2.me/theorems/bfecabfd-ca7e-40d0-a10f-b30fc7bf104f
-- title:
--   Fiber Bundle: horizontal or vertical weight of normalized horizontal minimal
-- statement:
--   For a normalized horizontal-weight-minimal representative with nonzero base
--   cochain, the strict-descent branch is impossible.  Hence either the
--   horizontal sector occupies at least half a fiber or the vertical sector
--   satisfies the large-shadow inverse-degree bound.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L2530-L2587
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L2530-L2587

import Definitions.hex_3c.hex_14.Def_QEC_Coding_FiberBundle_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.horizontal_or_vertical_weight_of_normalized_horizontal_minimal
    {r typeCount ell Delta : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (x : Word (ZMod 2) (Fin (4 * r)))
    (u : Word (ZMod 2)
      (C0Index (Fin (3 * r)) (ZMod (ell * ell))))
    (hx : x ≠ 0)
    (hu : C0FibersNormalized u)
    (hMinimal : IsHorizontalWeightMinimal baseSample twistSample x u)
    (hDelta : 0 < Delta)
    (hDegree : RandomBase.HasDegreeWindows (Delta := Delta) baseSample)
    (hExpansion :
      RandomBase.HasStrongSmallSetExpansion (Delta := Delta) baseSample) :
    Fintype.card (ZMod (ell * ell)) ≤
        2 * HammingWeight
          (horizontalComponent
            (horizontalBaseLift
                (baseZero := Fin (3 * r))
                (fiberZero := ZMod (ell * ell))
                (fiberOne := ZMod (ell * ell)) x +
              bundleCoboundary
                (RandomTwist.fiberBundleData baseSample twistSample) u)) ∨
      6 * r <
        100000 * Delta *
          HammingWeight
            (verticalComponent
              (horizontalBaseLift
                  (baseZero := Fin (3 * r))
                  (fiberZero := ZMod (ell * ell))
                  (fiberOne := ZMod (ell * ell)) x +
                bundleCoboundary
                  (RandomTwist.fiberBundleData baseSample twistSample) u)) := by sorry
