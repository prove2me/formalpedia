-- Prove2me | Theorems.hex_87.hex_9a.Thm_GlobalTheory_SW_RecSum_wG_unitv
-- name    : GlobalTheory.SW.RecSum.wG_unitv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:28:35.019372+00:00
-- url     : https://prove2.me/theorems/879a038f-4ca7-528a-8d68-ae2c61cf7400
-- title:
--   Rec Sum: w G unitv
-- statement:
--   The Rec Sum construction uses the w G unitv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L416-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LevelTestFunctionFiniteSumEquivariant.lean#L416-L428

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

theorem GlobalTheory.SW.RecSum.wG_unitv (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (he : Even n)
    (hΛ : Λ ∈ Vset E n M) {S : Lt E r} (hS : SelfD X S) {γ : GL (Fin r) E} (hγ : IsUn X γ)
    (hS' : SelfD X (mapL γ S)) {v₀ v₀' : TF n g} (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀)
    (h0' : IsVac X bas D.w (tens (stdL E n) (mapL γ S)) v₀') {t : ℂ} (ht : ‖t‖ = 1)
    (e : wG X bas idx γ v₀ = t • v₀') :
    wG X bas idx γ (unitv (projA X bas D.w (tens Λ S) v₀)) =
      t • unitv (projA X bas D.w (tens Λ (mapL γ S)) v₀') := by sorry
