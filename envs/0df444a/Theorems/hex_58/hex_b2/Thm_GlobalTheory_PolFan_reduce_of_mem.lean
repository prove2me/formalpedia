-- Prove2me | Theorems.hex_58.hex_b2.Thm_GlobalTheory_PolFan_reduce_of_mem
-- name    : GlobalTheory.PolFan.reduce_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:47:39.49748+00:00
-- url     : https://prove2.me/theorems/58b22e85-de53-5833-9f45-a56f441a7153
-- title:
--   Pol Fan: reduce of mem
-- statement:
--   The Pol Fan construction uses the reduce of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BarycentricSubdivisionStarStepCells.lean#L86-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BarycentricSubdivisionStarStepCells.lean#L86-L121

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_2b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionInvariantPolyhedralFanStatement
import Definitions.hex_19.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorZeroOneBarycentresPolyFanStatement
import Definitions.hex_f7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCellStatement
import Definitions.hex_ab.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntLinearFormCuttingSubcellStatement
import Definitions.hex_2c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimLeOfAddCellGeneratorsStatement
import Definitions.hex_a8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionBarycentreCellNextStageStatement
import Definitions.hex_48.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BarycentricSubdivisionStarStepCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X]

theorem GlobalTheory.PolFan.reduce_of_mem {m n n' : ℕ} {G : Fin m → LinearMap.BilinForm ℤ X} {δ : Fin n → LinearMap.BilinForm ℤ X}
    (hG : IsCell bar φ G) (hδ : IsCell bar φ δ) (hcov : ∀ k, InRCone G (δ k)) {β₀ : LinearMap.BilinForm ℤ X}
    (hin : InRCone δ β₀) {s : Fin n' ↪ Fin n} {h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ} (hcut : IsFaceCut δ s h)
    (hpos : 0 < h β₀) :
    ∃ (m' : ℕ) (s' : Fin m' ↪ Fin m) (h' : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsFaceCut G s' h' ∧ 0 < h' β₀ ∧
      ∀ k, InRCone (fun l => G (s' l)) (δ (s k)) := by sorry
