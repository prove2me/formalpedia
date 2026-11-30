-- Prove2me | Theorems.hex_a6.hex_cf.Thm_GlobalTheory_Dict_SumFree_sum_classes
-- name    : GlobalTheory.Dict.SumFree.sum_classes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:33:48.846131+00:00
-- url     : https://prove2.me/theorems/a6cf0498-d389-59f6-8dad-9be5fbef2fe2
-- title:
--   Sum Free: sum classes
-- statement:
--   The Sum Free construction uses the sum classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L440-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L440-L471

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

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

theorem GlobalTheory.Dict.SumFree.sum_classes {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}
    (hA : TensVac.Good X w A) {v v' : TF n g} (hv : IsVac X bas w A v) (hv' : IsVac X bas w A' v')
    [Fintype (A ⧸ A'.addSubgroupOf A)] (δ : A ⧸ A'.addSubgroupOf A → A)
    (hδ : ∀ q, QuotientAddGroup.mk (δ q) = q) :
    ∑ q, epsW X w (δ q : Matrix (Fin n) (Fin r) E) • heisG X bas (δ q) v' =
      ((A'.relIndex A : ℕ) * SW.ip v' v) • v := by sorry
