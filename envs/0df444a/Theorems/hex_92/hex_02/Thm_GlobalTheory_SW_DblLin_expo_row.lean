-- Prove2me | Theorems.hex_92.hex_02.Thm_GlobalTheory_SW_DblLin_expo_row
-- name    : GlobalTheory.SW.DblLin.expo_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:13:45.81616+00:00
-- url     : https://prove2.me/theorems/920266aa-7b46-5b7d-93e0-ac8be45053b2
-- title:
--   Dbl Lin: expo row
-- statement:
--   The Dbl Lin construction uses the expo row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledThetaTestFunctionSesquilinearHeisenberg.lean#L251-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DoubledThetaTestFunctionSesquilinearHeisenberg.lean#L251-L281

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenberg
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblLin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)

theorem GlobalTheory.SW.DblLin.expo_row (hs : IsSympl X bas) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (y₁ y₂ : Fin r → E) (z w : Fin g → ℂ) :
    ∑ τ, cz' X idx x₁ x₂ τ (z + per X x₁ y₁ ∘ idx, w + star (per X x₂ y₂ ∘ idx)) ⬝ᵥ
      (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ
        cz X idx x₁ x₂ τ (z + per X x₁ y₁ ∘ idx, w + star (per X x₂ y₂ ∘ idx)) =
    hermForm (Hm X bas idx x₁) (z + (1 / 2 : ℂ) • (per X x₁ y₁ ∘ idx)) (per X x₁ y₁ ∘ idx) +
      conj (hermForm (Hm X bas idx x₂) (star w + (1 / 2 : ℂ) • (per X x₂ y₂ ∘ idx))
        (per X x₂ y₂ ∘ idx)) +
      ∑ τ, cz' X idx x₁ x₂ τ (z, w) ⬝ᵥ (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ cz X idx x₁ x₂ τ (z, w) +
      2 * I * ∑ τ : X.Ψ, (Data.emb τ.1 (y₁ - y₂) ⬝ᵥ dblZ X x₁ x₂ τ *ᵥ star (Data.emb τ.1 (y₁ - y₂)) +
        Data.emb τ.1 (y₁ - y₂) ⬝ᵥ cz X idx x₁ x₂ τ (z, w) +
        cz' X idx x₁ x₂ τ (z, w) ⬝ᵥ star (Data.emb τ.1 (y₁ - y₂))) +
      I * ((Algebra.trace ℚ E (∑ a, bv X y₁ y₂ a * cc ((y₁ - y₂) a)) : ℚ) : ℂ) := by sorry
