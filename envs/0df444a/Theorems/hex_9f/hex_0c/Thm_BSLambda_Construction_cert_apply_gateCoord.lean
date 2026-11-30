-- Prove2me | Theorems.hex_9f.hex_0c.Thm_BSLambda_Construction_cert_apply_gateCoord
-- name    : BSLambda.Construction.cert_apply_gateCoord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T00:49:22.571842+00:00
-- url     : https://prove2.me/theorems/9f0c1abf-b31a-4ffa-8f9c-92b9a893d99d
-- title:
--   Construction: cert apply gate Coord
-- statement:
--   On a gate coordinate of an outgoing arc, `P_i` fixes the coordinate to `false`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/Construction/Basic.lean#L115-L117
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/Construction/Basic.lean#L115-L117

module
public import Definitions.hex_6b.hex_37.Def_LeanPool_BlockSpectralSensitivity_Defs_Sensitivity
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
public import Definitions.hex_36.hex_2f.Def_LeanPool_BlockSpectralSensitivity_Defs_Tournament
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.Construction
variable {ι : Type*} {r : ℕ}
variable [DecidableEq ι]
variable {Arc : ι → ι → Bool} {γ : ι → ι → Fin r} {i j : ι} {v : Coord ι r} {b : Bool}

theorem BSLambda.Construction.cert_apply_gateCoord (hji : j ≠ i) (hij : Arc i j) :
    cert Arc γ i (gateCoord γ i j) = some false := by sorry
