-- Prove2me | Theorems.hex_b3.hex_98.Thm_GlobalTheory_SatInd_heckeVec_multiProd
-- name    : GlobalTheory.SatInd.heckeVec_multiProd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:16:33.636277+00:00
-- url     : https://prove2.me/theorems/b39839dd-a5d6-5e32-83a5-ab15374086fb
-- title:
--   Sat Ind: hecke Vec multi Prod
-- statement:
--   The Sat Ind construction uses the hecke Vec multi Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L211-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SatakeParameterSphericalProductSpehQuotients.lean#L211-L244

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] (e : (Σ a, m a) ≃ n) {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (Levi k m) W}
variable {X : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  {π : ∀ a, Representation ℂ (GL (m a) k) (X a)}

theorem GlobalTheory.SatInd.heckeVec_multiProd (hK : IsCommensurated (KO k n)) {h : GL n k → ℂ} (hh : h ∈ Hecke ℂ (KO k n))
    (hs : ∀ a, IsSmooth (π a)) {x : ∀ a, X a} {f : IndSp e (piTensor π)} (hf : f ∈ fixed (multiProd e π) (KO k n))
    {r : ℂ} (h1 : f.1.1 1 = r • PiTensorProduct.tprod ℂ x) (p : GL n k ⧸ KO k n → parab k e)
    (hp : ∀ c, ((p c : GL n k) : GL n k ⧸ KO k n) = c) (ω : GL n k ⧸ KO k n → α → ℂ)
    (hω : ∀ c, h (p c) ≠ 0 → ∀ a,
      idem (hs a) GlobalTheory.SplitFlip.isCompact_KO (π a (leviProj k e (p c) a) (x a)) = ω c a • x a) :
    heckeVec (multiProd e π) (KO k n) h f =
      (∑ᶠ c, h (p c) * (deltaHalf k m (leviProj k e (p c)) : ℂ) * ∏ a, ω c a) • f := by sorry
