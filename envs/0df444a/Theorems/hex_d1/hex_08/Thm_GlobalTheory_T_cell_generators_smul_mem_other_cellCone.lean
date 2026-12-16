-- Prove2me | Theorems.hex_d1.hex_08.Thm_GlobalTheory_T_cell_generators_smul_mem_other_cellCone
-- name    : GlobalTheory.T.cell_generators_smul_mem_other_cellCone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:24.459423+00:00
-- url     : https://prove2.me/theorems/d108e158-53b7-5fb5-8dbd-ee30d3fa8ca8
-- title:
--   T: cell generators smul mem other cell Cone
-- statement:
--   The T construction uses the cell generators smul mem other cell Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellGeneratorsSmulMemOtherCellConeStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CellGeneratorsSmulMemOtherCellConeStatement.lean#L7-L12

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorsSmulMemOtherCellCone
import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_35.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorsSmulMemOtherCellConeStatement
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

theorem GlobalTheory.T.cell_generators_smul_mem_other_cellCone : ∀ {O : Type} [CommRing O] (bar : O → O) (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X]
    [Module.Finite O X] {m m' : ℕ} (δ : Fin m → LinearMap.BilinForm ℤ X) (γ : Fin m' → LinearMap.BilinForm ℤ X)
    (c : Fin m' → ℝ), IsCell bar φ δ → IsCell bar φ γ → (∀ j, 0 ≤ c j) →
    ∑ i, toReal (δ i) = ∑ j, c j • toReal (γ j) →
    ∀ i, ∃ (k : ℕ) (a : Fin m' → ℕ), 0 < k ∧ k • δ i = ∑ j, a j • γ j := by sorry
