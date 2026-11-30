-- Prove2me | Theorems.hex_ad.hex_59.Thm_GlobalTheory_Dict_SumFree_ip_pos
-- name    : GlobalTheory.Dict.SumFree.ip_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:37:50.315232+00:00
-- url     : https://prove2.me/theorems/ad59c1c8-2400-5b2c-9a9f-ccbd4bf7c622
-- title:
--   Sum Free: ip pos
-- statement:
--   The Sum Free construction uses the ip pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L537-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L537-L563

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he

theorem GlobalTheory.Dict.SumFree.ip_pos {D : SW.Level X} {Λ' Λ'' : Lt E n} (hΛ' : Λ' ∈ Vset E n 1) (hΛ'' : Λ'' ∈ Vset E n 1)
    {S : Lt E r} (hS : SelfD X S) {v₀ : TF n g} (h0 : IsVac X bas D.w (tens (stdL E n) S) v₀)
    (h : tens Λ' S ≤ (tens Λ' S ⊓ tens (stdL E n) S) ⊔ (tens Λ' S ⊓ tens Λ'' S)) :
    (tens Λ'' S).relIndex (tens Λ' S) ≠ 0 ∧
      SW.ip (unitv (projA X bas D.w (tens Λ' S) v₀)) (unitv (projA X bas D.w (tens Λ'' S) v₀)) =
        (Real.sqrt (((tens Λ'' S).relIndex (tens Λ' S) : ℝ)⁻¹) : ℝ) := by sorry
