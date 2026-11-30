-- Prove2me | Theorems.hex_c7.hex_5b.Thm_TunnellMap_aResidualSign_signAct
-- name    : TunnellMap.aResidualSign_signAct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T16:02:14.180199+00:00
-- url     : https://prove2.me/theorems/c75b4732-3bb5-40c0-81a0-8f0cac961f4d
-- title:
--   Tunnell Map: a Residual Sign sign Act
-- statement:
--   The Tunnell Map construction uses the a Residual Sign sign Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L259-L264
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L259-L264

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}

theorem TunnellMap.aResidualSign_signAct {n : ℤ} (hnpos : 0 < n) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (o : (aResidualInvolution n hnpos).Orbit) :
    aResidualSign hnpos
        (signActA hnpos σ (canonicalAResidualRepresentative hnpos o)) = σ := by sorry
