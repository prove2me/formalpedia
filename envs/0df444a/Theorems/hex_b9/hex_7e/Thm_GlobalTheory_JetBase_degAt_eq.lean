-- Prove2me | Theorems.hex_b9.hex_7e.Thm_GlobalTheory_JetBase_degAt_eq
-- name    : GlobalTheory.JetBase.degAt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:39.33034+00:00
-- url     : https://prove2.me/theorems/b97e6b6f-1a95-55e3-b0a3-6bed5bd5d6d9
-- title:
--   Jet Base: deg At eq
-- statement:
--   The Jet Base construction uses the deg At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorBoundAtEmbeddingOfComplexOpNormSq.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorBoundAtEmbeddingOfComplexOpNormSq.lean#L57-L80

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.JetBase
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.PaddedLastEntry
variable {K : Type} [Field K] [StarRing K] (σ : K →+* ℂ) {ι : Type} [Fintype ι]
variable {a b : ℕ}
omit [StarRing K]

theorem GlobalTheory.JetBase.degAt_eq (lam nu : ι → DomWeight a) (lam' : ι → DomWeight b) (hw : ∀ τ, StepWeights (lam τ) (nu τ) (lam' τ))
    (P : Pol K ι a) (hP : P ∈ Formalism.L2.DIV.VV K lam) (μ : ((ι × Fin b × Fin b) ⊕ DVar ι a b) →₀ ℕ)
    (hμ : μ ∈ (subD K ι a b (P * ∏ τ, frDet K a τ ^ lastEntry (nu τ))).support) (τ : ι) :
    ((degAt (μ.comapDomain Sum.inr Sum.inr_injective.injOn) τ : ℕ) : ℤ) = ∑ i, (nu τ).w i := by sorry
