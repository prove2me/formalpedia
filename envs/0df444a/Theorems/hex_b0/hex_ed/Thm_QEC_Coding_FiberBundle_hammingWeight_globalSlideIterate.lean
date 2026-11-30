-- Prove2me | Theorems.hex_b0.hex_ed.Thm_QEC_Coding_FiberBundle_hammingWeight_globalSlideIterate
-- name    : QEC.Coding.FiberBundle.hammingWeight_globalSlideIterate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:54:20.137694+00:00
-- url     : https://prove2.me/theorems/b0edcccd-a7ff-423d-a1c3-081c7aa58067
-- title:
--   Fiber Bundle: hamming Weight global Slide Iterate
-- statement:
--   Finite global sliding preserves total Hamming weight exactly.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L4764-L4782
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/HomologyRepresentatives.lean#L4764-L4782

import Definitions.hex_19.hex_6a.Def_QEC_Coding_FiberBundle_CohomologyRepresentatives
import Definitions.hex_6e.hex_cf.Def_QEC_Coding_FiberBundle_TwistGraph
import Definitions.hex_d5.hex_2d.Def_QEC_Coding_FiberBundle_HomologyRepresentatives
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.hammingWeight_globalSlideIterate
    {r typeCount ell : Nat}
    [NeZero typeCount] [NeZero ell] [NeZero (ell - 1)]
    (baseSample : RandomBase.Sample r)
    (twistSample : RandomTwist.Sample r typeCount ell)
    (z : Word (ZMod 2)
      (QubitIndex (Fin (3 * r)) (Fin (4 * r))
        (ZMod (ell * ell)) (ZMod (ell * ell))))
    (hz :
      z ∈ (chainComplex
        (RandomTwist.fiberBundleData baseSample twistSample)
        ).middleCycleCode.carrier)
    (k : Nat) :
    HammingWeight (globalSlideIterate baseSample twistSample z k) =
      HammingWeight z := by sorry
