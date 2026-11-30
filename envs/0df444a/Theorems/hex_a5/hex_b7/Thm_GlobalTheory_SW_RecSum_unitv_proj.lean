-- Prove2me | Theorems.hex_a5.hex_b7.Thm_GlobalTheory_SW_RecSum_unitv_proj
-- name    : GlobalTheory.SW.RecSum.unitv_proj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:22:15.940477+00:00
-- url     : https://prove2.me/theorems/a5b7021c-9012-516c-9eb2-6987d522c590
-- title:
--   Rec Sum: unitv proj
-- statement:
--   The Rec Sum construction uses the unitv proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L393-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L393-L404

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_09.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructurePropertiesStatement
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.RecSum
open TensLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {D : Level X} {M : ℕ} {Λ : Lt E n} {L : Lt E r}

theorem GlobalTheory.SW.RecSum.unitv_proj (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (he : Even n)
    (hΛ : Λ ∈ Vset E n M) {S : Lt E r} (hS : SelfD X S) {v₀ v : TF n g}
    (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀) (hv : IsVac X bas D.w (tens Λ S) v) :
    SW.ip v₀ v ≠ 0 ∧
      unitv (projA X bas D.w (tens Λ S) v₀) = (SW.ip v₀ v / ‖SW.ip v₀ v‖) • v := by sorry
