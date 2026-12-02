-- Prove2me | Theorems.hex_ce.hex_34.Thm_GlobalTheory_Dict_ColVac_prod_hAct
-- name    : GlobalTheory.Dict.ColVac.prod_hAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:33.497966+00:00
-- url     : https://prove2.me/theorems/ce348ef7-6824-5fa8-90ae-b7aeb824ced9
-- title:
--   Col Vac: prod h Act
-- statement:
--   The Col Vac construction uses the prod h Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L195-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaVacuumUnitaryColumnChangeUnitFactor.lean#L195-L212

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactor
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ColVac
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable (X : Data E r) (idx : Fin g ≃ X.Ψ × Fin r)
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)

theorem GlobalTheory.Dict.ColVac.prod_hAct {h : Matrix (Fin n) (Fin n) E} (hu : ccT h * h = 1) {φ₁ φ₂ φ₁' φ₂' : TF n g}
    {ψ ψ' : Matrix (Fin n) (Fin r) E → ℂ} (d : IsDbl X bas idx φ₁ φ₂ ψ) (d' : IsDbl X bas idx φ₁' φ₂' ψ')
    (e : ∀ y, ψ' (h * y) = ψ y) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (z₁ z₂ : Fin n → Fin g → ℂ) :
    thA X bas idx φ₁' x₁ (Dict.hAct X idx h z₁) * conj (thA X bas idx φ₂' x₂ (Dict.hAct X idx h z₂)) =
      thA X bas idx φ₁ x₁ z₁ * conj (thA X bas idx φ₂ x₂ z₂) := by sorry
