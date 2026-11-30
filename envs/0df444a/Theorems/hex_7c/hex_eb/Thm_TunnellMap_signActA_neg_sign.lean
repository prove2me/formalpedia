-- Prove2me | Theorems.hex_7c.hex_eb.Thm_TunnellMap_signActA_neg_sign
-- name    : TunnellMap.signActA_neg_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:10:55.409014+00:00
-- url     : https://prove2.me/theorems/7ceb3637-c7e7-48a5-8fb0-3bf41a30667d
-- title:
--   Tunnell Map: sign Act A neg sign
-- statement:
--   The Tunnell Map construction uses the sign Act A neg sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L200-L203
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L200-L203

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
variable {n : ℤ}

theorem TunnellMap.signActA_neg_sign {n : ℤ} (hnpos : 0 < n) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (y : AResidual n) :
    signActA hnpos (-σ) y = negAResidual (signActA hnpos σ y) := by sorry
