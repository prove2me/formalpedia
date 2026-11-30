-- Prove2me | Theorems.hex_cd.hex_7d.Thm_QEC_Coding_FiberBundle_bundleCoboundary_normalizeC0Fibers
-- name    : QEC.Coding.FiberBundle.bundleCoboundary_normalizeC0Fibers
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:55:48.028613+00:00
-- url     : https://prove2.me/theorems/cd7d835f-3fc6-4edf-bd3b-4d407744f822
-- title:
--   Fiber Bundle: bundle Coboundary normalize C0 Fibers
-- statement:
--   Bundle coboundaries respect the explicit normalization decomposition.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L654-L667
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/CohomologyDistance.lean#L654-L667

import Definitions.hex_3c.hex_14.Def_QEC_Coding_FiberBundle_Distance
import Definitions.hex_2d.hex_fd.Def_QEC_Coding_FiberBundle_RandomBase_Expansion
import Definitions.hex_60.hex_1e.Def_QEC_Coding_FiberBundle_RandomTwist
import Definitions.hex_f5.hex_14.Def_QEC_Coding_FiberBundle_CohomologyDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
universe u

theorem QEC.Coding.FiberBundle.bundleCoboundary_normalizeC0Fibers
    {baseZero baseOne fiberZero fiberOne : Type u}
    [Fintype baseZero] [DecidableEq baseZero]
    [Fintype baseOne] [DecidableEq baseOne]
    [Fintype fiberZero] [DecidableEq fiberZero]
    [Fintype fiberOne] [DecidableEq fiberOne]
    (D : Data baseZero baseOne fiberZero fiberOne)
    (u : Word (ZMod 2) (C0Index baseZero fiberZero)) :
    bundleCoboundary D (normalizeC0Fibers u) =
      bundleCoboundary D u +
        bundleCoboundary D (normalizationToggleWord u) := by sorry
