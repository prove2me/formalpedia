-- Prove2me | Theorems.hex_ce.hex_db.Thm_TunnellMap_FreeInvolution_signAct_mul
-- name    : TunnellMap.FreeInvolution.signAct_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T16:00:43.650039+00:00
-- url     : https://prove2.me/theorems/cedb20fc-6431-4058-aa8e-ac82d4087583
-- title:
--   Free Involution: sign Act mul
-- statement:
--   The Free Involution construction uses the sign Act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L48-L51
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L48-L51

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)

theorem TunnellMap.FreeInvolution.signAct_mul (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (x : X) : I.signAct σ (I.signAct τ x) = I.signAct (σ * τ) x := by sorry
