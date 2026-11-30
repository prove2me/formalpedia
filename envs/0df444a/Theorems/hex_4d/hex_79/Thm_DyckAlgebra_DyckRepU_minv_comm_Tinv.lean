-- Prove2me | Theorems.hex_4d.hex_79.Thm_DyckAlgebra_DyckRepU_minv_comm_Tinv
-- name    : DyckAlgebra.DyckRepU.minv_comm_Tinv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T23:06:20.565796+00:00
-- url     : https://prove2.me/theorems/4d790712-a097-4fd4-95df-8c8d09623de1
-- title:
--   Dyck Rep U: minv comm Tinv
-- statement:
--   The Dyck Rep U construction uses the minv comm Tinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Aqt/Theta.lean#L401-L412
-- source:
--   https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Aqt/Theta.lean#L401-L412

import Definitions.hex_8e.hex_eb.Def_RequestProject_Aqt_Rep
import Definitions.hex_e5.hex_9a.Def_RequestProject_Aqt_Theta
set_option autoImplicit true
open DyckAlgebra
open scoped BigOperators
universe v
attribute [instance] ThetaData.ring ThetaData.algebra
open DyckAlgebra.DyckRepU
variable {𝕜 : Type*} [Field 𝕜] {q cQ2 : 𝕜} (ρ : DyckRepU 𝕜 q cQ2)

theorem DyckAlgebra.DyckRepU.minv_comm_Tinv (j : ℕ) (hj : 2 ≤ j) :
    ρ.minv * ρ.Tinv j = ρ.Tinv j * ρ.minv := by sorry
