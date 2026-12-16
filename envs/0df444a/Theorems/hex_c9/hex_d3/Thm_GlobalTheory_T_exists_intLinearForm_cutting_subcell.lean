-- Prove2me | Theorems.hex_c9.hex_d3.Thm_GlobalTheory_T_exists_intLinearForm_cutting_subcell
-- name    : GlobalTheory.T.exists_intLinearForm_cutting_subcell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:39:12.02436+00:00
-- url     : https://prove2.me/theorems/c9d3ece4-a91c-54ee-9b77-3fd4015aa512
-- title:
--   T: exists int Linear Form cutting subcell
-- statement:
--   The T construction uses the exists int Linear Form cutting subcell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntLinearFormCuttingSubcellStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntLinearFormCuttingSubcellStatement.lean#L8-L9

import Mathlib
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcell
import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_ab.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcellStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_intLinearForm_cutting_subcell : ∀ (O : Type) [CommRing O] (bar : O → O) (φ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m n : ℕ) (G : Fin m → LinearMap.BilinForm ℤ X) (δ : Fin n → LinearMap.BilinForm ℤ X), IsCell bar φ G → IsCell bar φ δ → (∀ k, InRCone G (δ k)) → ∃ h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, (∀ j, 0 ≤ h (G j)) ∧ (∀ k, h (δ k) = 0) ∧ ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone G β → h β = 0 → InRCone δ β := by sorry
