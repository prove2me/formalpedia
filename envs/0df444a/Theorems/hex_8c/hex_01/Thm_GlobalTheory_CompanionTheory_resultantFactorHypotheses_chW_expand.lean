-- Prove2me | Theorems.hex_8c.hex_01.Thm_GlobalTheory_CompanionTheory_resultantFactorHypotheses_chW_expand
-- name    : GlobalTheory.CompanionTheory.resultantFactorHypotheses.chW_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:03.550975+00:00
-- url     : https://prove2.me/theorems/8c01db90-c06c-510e-908c-eddf99384640
-- title:
--   resultant Factor Hypotheses: ch W expand
-- statement:
--   The resultant Factor Hypotheses construction uses the ch W expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L295-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/G2OfLocalOrbitCharacter.lean#L295-L326

import Mathlib
import Definitions.hex_04.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_GlobalComplexCoefficients
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_34.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLaplaceFactorisation
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Definitions.hex_e9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportOfStTw2NeZero
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_G2OfLocalOrbitCharacter
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.CompanionTheory.resultantFactorHypotheses.chW_expand (hU : Unr E) {n a : ℕ} (e : InfinitePlace E → ℤ) (lam : InfinitePlace E → DomWeight n)
    (κ : InfinitePlace E → Type) [∀ v, Fintype (κ v)] (l₁ : ∀ v, κ v → DomWeight a)
    (l₂ : ∀ v, κ v → DomWeight (n - a)) (ε : ∀ v, κ v → ℂ)
    (hL : ∀ v, ∀ Q₁ Q₂ : ℂ[X], Q₁.Monic → Q₂.Monic → Q₁.natDegree = a → Q₂.natDegree = n - a → (Q₁ * Q₂).Separable →
      (∀ z ∈ (Q₁ * Q₂).roots, ‖z‖ = 1) →
      ((resultant Q₁ Q₂ / (‖resultant Q₁ Q₂‖ : ℂ)) ^ e v * ‖resultant Q₁ Q₂‖) * (starRingEnd ℂ) (chAt (lam v) (Q₁ * Q₂)) =
        ∑ j, ε v j * (starRingEnd ℂ) (chAt (l₁ v j) Q₁) * (starRingEnd ℂ) (chAt (l₂ v j) Q₂))
    {p₁ p₂ : E[X]} (h₁ : p₁ ∈ Ell E a) (h₂ : p₂ ∈ Ell E (n - a)) (hc : IsCoprime p₁ p₂) :
    (∏ v : InfinitePlace E, ((resultant (p₁.map v.embedding) (p₂.map v.embedding) /
        (‖resultant (p₁.map v.embedding) (p₂.map v.embedding)‖ : ℂ)) ^ e v *
          ‖resultant (p₁.map v.embedding) (p₂.map v.embedding)‖)) * chW lam (p₁ * p₂) =
      ∑ s : ∀ v, κ v, (∏ v, ε v (s v)) * chW (fun v => l₁ v (s v)) p₁ * chW (fun v => l₂ v (s v)) p₂ := by sorry
