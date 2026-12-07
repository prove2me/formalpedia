-- Prove2me | Theorems.hex_61.hex_19.Thm_PositivityTheory_Pf1_LocalLanglands_HeckeKernelConditions_RootOfUnityValuation_main
-- name    : PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:41.041291+00:00
-- url     : https://prove2.me/theorems/6119fad2-b8a5-5788-bdac-71a3546e2a15
-- title:
--   Root Of Unity Valuation: main
-- statement:
--   The Root Of Unity Valuation construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L191-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ExistsPowEqOneOfValuationEqOne.lean#L191-L374

import Definitions.hex_20.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCond
import Definitions.hex_43.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondGlob
import Definitions.hex_0c.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_HasExponentMulOfIsUnram
import Definitions.hex_c5.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LaurentMonomialEqOneOfCircle
import Definitions.hex_53.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_KernelCondTwCircleOfRootsOfUnity
import Definitions.hex_78.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ExistsPowEqOneOfValuationEqOne
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main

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
open GlobalTheory.WeilRestrict
variable {Ω : Type} [Field Ω] {A : ValuationSubring Ω}
open scoped Classical

theorem PositivityTheory.Pf1.LocalLanglands.HeckeKernelConditions.RootOfUnityValuation.main {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {v : HeightOneSpectrum (𝓞 K)}
    {h : IsPlaceOver A v} {ψ : AddChar (v.adicCompletion K) Circle} (H : KernelCondTw h ψ {1})
    {r : ℕ} {L : Fin r → Type} [∀ i, Field (L i)] [∀ i, NumberField (L i)] [∀ i, Algebra (L i) Ω]
    [∀ i, IsAlgClosure (L i) Ω] [∀ i, Algebra K (L i)] [∀ i, IsScalarTower K (L i) Ω]
    {v' : ∀ i, HeightOneSpectrum (𝓞 (L i))} {h' : ∀ i, IsPlaceOver A (v' i)} (hloc : ∀ i, IsLocalExt (L i) h)
    {ψ' : ∀ i, AddChar ((v' i).adicCompletion (L i)) Circle} (hψc : ∀ i, Continuous (ψ' i))
    (hψtr : ∀ i (z : L i), ψ' i (algebraMap (L i) _ z) = ψ (algebraMap K _ (Algebra.trace K (L i) z)))
    {a : ∀ i, Weil (h' i) →* ((v' i).adicCompletion (L i))ˣ} (ha : ∀ i, IsLocalArtin (h' i) (a i))
    (c : Fin r → ℤ) {x₀ : Fin r → WD h}
    (hx₀ : ∀ i, Induces (WD.lpOfChar (h' i) ((1 : ((v' i).adicCompletion (L i))ˣ →* ℂˣ).comp (a i))
      ((ha i).smooth (isSmoothChar_of_isUnram fun _ _ => rfl))) (x₀ i))
    {t : ℝ} {e₀ : Fin r → ℂ} (ht : 0 < t) (he₀ : ∀ i, IsTateMeas (ψ' i) t 1 (e₀ i)) (n : ℕ) :
    ∀ (χ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ) (hχ : ∀ i, IsSmoothChar (χ i))
      (x : Fin r → WD h) (z : Fin r → ℂˣ) (φ : ∀ i, ((v' i).adicCompletion (L i))ˣ →* ℂˣ),
      (∀ i, IsOfFinOrder (φ i)) →
      (∀ i (σ' : Weil (h' i)) (σ : Weil h), (∀ w : Ω, (σ : G K Ω) w = (σ' : G (L i) Ω) w) →
        χ i (a i σ') = φ i (a i σ') * GlobalTheory.WeilDeligne.unrChar h (z i) σ) →
      (Finset.univ.filter fun i => ¬ IsRoot (z i)).card ≤ n →
      (∀ i, Induces (WD.lpOfChar (h' i) ((χ i).comp (a i)) ((ha i).smooth (hχ i))) (x i)) →
      (∀ σ, ∏ i, (x i).charPol σ ^ (c i).toNat * (x₀ i).charPol σ ^ (-c i).toNat =
        ∏ i, (x₀ i).charPol σ ^ (c i).toNat * (x i).charPol σ ^ (-c i).toNat) →
      ∀ (e : Fin r → ℂ), (∀ i, IsTateMeas (ψ' i) t (χ i) (e i)) → ∏ i, (e i / e₀ i) ^ (c i) = 1 := by sorry
