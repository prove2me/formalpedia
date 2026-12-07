-- Prove2me | Theorems.hex_c1.hex_60.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_sum_identity
-- name    : GlobalTheory.CompanionTheory.resultantFactorHypotheses.sum_identity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:00.545494+00:00
-- url     : https://prove2.me/theorems/c1600c9f-3e32-5f2a-86bf-c2d3b8047ed6
-- title:
--   resultant Factor Hypotheses: sum identity
-- statement:
--   The resultant Factor Hypotheses construction uses the sum identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L372-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L372-L418

import Mathlib
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.resultantFactorHypotheses
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.resultantFactorHypotheses.sum_identity (hEL : EllLocal) (hKO : KapOrbAE) (hU : Unr E) {n a : ℕ} (ha : a ≤ n) {μ : HChar E}
    {e : InfinitePlace E → ℤ} (hμ : IsMu μ e) {S : Set (Pl E)} (hS : IsSection S)
    (lam : InfinitePlace E → DomWeight n)
    (κ : InfinitePlace E → Type) [∀ v, Fintype (κ v)] (l₁ : ∀ v, κ v → DomWeight a)
    (l₂ : ∀ v, κ v → DomWeight (n - a)) (ε : ∀ v, κ v → ℂ)
    (hL : ∀ v, ∀ Q₁ Q₂ : ℂ[X], Q₁.Monic → Q₂.Monic → Q₁.natDegree = a → Q₂.natDegree = n - a → (Q₁ * Q₂).Separable →
      (∀ z ∈ (Q₁ * Q₂).roots, ‖z‖ = 1) →
      ((resultant Q₁ Q₂ / (‖resultant Q₁ Q₂‖ : ℂ)) ^ e v * ‖resultant Q₁ Q₂‖) * (starRingEnd ℂ) (chAt (lam v) (Q₁ * Q₂)) =
        ∑ j, ε v j * (starRingEnd ℂ) (chAt (l₁ v j) Q₁) * (starRingEnd ℂ) (chAt (l₂ v j) Q₂))
    {K' : ∀ w : Pl E, Subgroup (UL n w)} {f : ∀ w : Pl E, UL n w → ℂ} (hf : GlobalTheory.BCT.IsTest (KL n) K' f)
    {φ : ∀ w : Pl E, GLw a w × GLw (n - a) w → ℂ} (hT : IsTestP φ)
    (hM : ∀ w ∈ S, GlobalTheory.BCT.Match n a (n - a) w (μ.loc w) (f w) (φ w)) :
    ∑ᶠ p ∈ {p : E[X] × E[X] | p.1 ∈ Ell E a ∧ p.2 ∈ Ell E (n - a) ∧ IsCoprime p.1 p.2},
        kap (p.1 * p.2) * chW lam (p.1 * p.2) * ∏ᶠ w ∈ S, kapOrb n w (atPl w p.1) (atPl w p.2) (f w) =
      ∑ s : ∀ v, κ v, (∏ v, ε v (s v)) * geomSt2 S (fun v => l₁ v (s v)) (fun v => l₂ v (s v)) φ := by sorry
