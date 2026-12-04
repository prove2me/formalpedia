-- Prove2me | Theorems.hex_5d.hex_6a.Thm_GlobalTheory_SatInd_exists_map_isSatVecGL
-- name    : GlobalTheory.SatInd.exists_map_isSatVecGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:16:19.819375+00:00
-- url     : https://prove2.me/theorems/5d6a1cdd-71e4-592c-9830-e3076e9a8e36
-- title:
--   Sat Ind: exists map is Sat Vec GL
-- statement:
--   The Sat Ind construction uses the exists map is Sat Vec GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L402-L439
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L402-L439

import Mathlib
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_1b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvalues
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_f9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SatakeParametersOfTwist
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatInd
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {c : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)

theorem GlobalTheory.SatInd.exists_map_isSatVecGL {X : Fin c → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    {R : ∀ a, Representation ℂ (GL (Fin (N a)) (w.adicCompletion E)) (X a)} {β : ∀ a, Fin (N a) → ℂˣ}
    {l : ∀ a, X a →ₗ[ℂ] ℂ} {y : ∀ a, X a} (h1 : ∀ a, l a (y a) = 1)
    (hl : ∀ a g, IsUpperB E w g → ∀ z, l a (R a g z) = chiDelta E w (fun i => (β a i : ℂ)) g * l a z)
    {F : IndSp (stdBlocks N h) (piTensor R)} (hF : F ∈ fixed (multiProd (stdBlocks N h) R) (KO _ (Fin n)))
    (hF1 : F.1.1 1 = PiTensorProduct.tprod ℂ y) :
    ∃ Y : IndSp (stdBlocks N h) (piTensor R) →ₗ[ℂ] (GL (Fin n) (w.adicCompletion E) → ℂ),
      (∀ g z, Y (multiProd (stdBlocks N h) R g z) = rightReg ℂ _ ℂ g (Y z)) ∧
        IsSatVecGL w (rightReg ℂ _ ℂ) (Y F) (∑ a, Finset.univ.val.map (β a)) := by sorry
