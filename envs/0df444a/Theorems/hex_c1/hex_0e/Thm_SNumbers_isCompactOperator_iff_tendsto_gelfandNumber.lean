-- Prove2me | Theorems.hex_c1.hex_0e.Thm_SNumbers_isCompactOperator_iff_tendsto_gelfandNumber
-- name    : SNumbers.isCompactOperator_iff_tendsto_gelfandNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T05:24:34.919578+00:00
-- url     : https://prove2.me/theorems/c10ec559-cb92-48e3-b89f-49a68c8f565e
-- title:
--   SNumbers: is Compact Operator iff tendsto gelfand Number
-- statement:
--   **Compactness is measured by the Gelfand numbers**: for a complete target
--   space, `S` is a compact operator if and only if `cₙ(S) → 0`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/AddOns/Compact.lean#L409-L413
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/AddOns/Compact.lean#L409-L413

module
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_f4.hex_4f.Def_SNumbers_EntropyBounds
public import Definitions.hex_26.hex_db.Def_SNumbers_Uniqueness
public import Definitions.hex_4f.hex_d5.Def_AddOns_Compact
set_option autoImplicit true
@[expose] public section
public section
universe u
open Filter Topology
open scoped Cardinal
open SNumbers
variable {𝕜 : Type u} [RCLike 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

theorem SNumbers.isCompactOperator_iff_tendsto_gelfandNumber [CompleteSpace Y]
    (S : X →L[𝕜] Y) :
    IsCompactOperator S ↔ Tendsto (gelfandNumber S) atTop (𝓝 0) := by sorry
