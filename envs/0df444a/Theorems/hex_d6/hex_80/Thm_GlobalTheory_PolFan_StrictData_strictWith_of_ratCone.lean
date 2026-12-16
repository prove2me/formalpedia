-- Prove2me | Theorems.hex_d6.hex_80.Thm_GlobalTheory_PolFan_StrictData_strictWith_of_ratCone
-- name    : GlobalTheory.PolFan.StrictData.strictWith_of_ratCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:31.526645+00:00
-- url     : https://prove2.me/theorems/d68033c0-df6c-506f-8ebd-caf71149c3dd
-- title:
--   Strict Data: strict With of rat Cone
-- statement:
--   The Strict Data construction uses the strict With of rat Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L100-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUniformStrictnessAndFaceCutBounds.lean#L100-L119

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]

theorem GlobalTheory.PolFan.StrictData.strictWith_of_ratCone (hP : IsPolyFanOn bar φ X) {m n N : ℕ} {ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ}
    {u : Fin m → LinearMap.BilinForm ℤ X} {v : Fin n → LinearMap.BilinForm ℤ X} (hu : StrictWith bar φ N ℓ u)
    (hub : ∀ j, u j ∈ balForms bar X) (hup : ∀ j y, 0 ≤ u j y y) (hvb : ∀ i, v i ∈ balForms bar X)
    (hvp : ∀ i y, 0 ≤ v i y y) (hvu : ∀ i, v i ∈ ratCone u) (huv : ∀ j, u j ∈ ratCone v) :
    StrictWith bar φ N ℓ v := by sorry
