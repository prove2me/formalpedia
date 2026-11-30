-- Prove2me | Theorems.hex_c9.hex_e8.Thm_QEC_Coding_FiberBundle_hammingWeight_horizontalComponent_negativeSlideCluster_le
-- name    : QEC.Coding.FiberBundle.hammingWeight_horizontalComponent_negativeSlideCluster_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:52:06.530119+00:00
-- url     : https://prove2.me/theorems/c9e8b72d-e6d1-4ca1-b1b1-68d3e3a5f4d5
-- title:
--   Fiber Bundle: hamming Weight horizontal Component negative Slide Cluster le
-- statement:
--   A support-induced cluster also has nonincreasing horizontal cost backward.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L2043-L2060
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L2043-L2060

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.hammingWeight_horizontalComponent_negativeSlideCluster_le
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (root : Fin (4 * r) × ZMod (ell * ell)) :
    HammingWeight
        (horizontalComponent
          (negativeStepSlide baseSample twistSample z
            (horizontalClusterSubchain
              baseSample twistSample z root))) ≤
      HammingWeight (horizontalComponent z) := by sorry
