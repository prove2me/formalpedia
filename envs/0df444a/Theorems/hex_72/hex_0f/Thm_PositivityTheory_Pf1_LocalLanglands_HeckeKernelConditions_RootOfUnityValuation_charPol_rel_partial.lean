-- Prove2me | Theorems.hex_72.hex_0f.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_RootOfUnityValuation_charPol_rel_partial
-- name    : PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.charPol_rel_partial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:06.488471+00:00
-- url     : https://prove2.me/theorems/720f5f4d-fc76-50c9-8836-9b137df03525
-- title:
--   Root Of Unity Valuation: char Pol rel partial
-- statement:
--   The Root Of Unity Valuation construction uses the char Pol rel partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L132-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L132-L173

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions
open PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation
open Polynomial
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.charPol_rel_partial {r : ℕ} (c : Fin r → ℤ) (x x₀ x' : Fin r → WD h) (σ : Weil h) (p : ℂ → Prop)
    (T : Fin r → Prop) (hxT : ∀ i, T i → ∀ μ ∈ (x i).eig σ, p μ) (hxN : ∀ i, ¬ T i → ∀ μ ∈ (x i).eig σ, ¬ p μ)
    (hx₀ : ∀ i, ∀ μ ∈ (x₀ i).eig σ, ¬ p μ) (s : ℂ)
    (hx'T : ∀ i, T i → (x' i).eig σ = ((x i).eig σ).map (· * s))
    (hx'N : ∀ i, ¬ T i → (x' i).eig σ = (x i).eig σ)
    (H : ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
      ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) :
    ∏ i, (x' i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
      ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x' i).charPol σ ^ (-c i).toNat := by sorry
