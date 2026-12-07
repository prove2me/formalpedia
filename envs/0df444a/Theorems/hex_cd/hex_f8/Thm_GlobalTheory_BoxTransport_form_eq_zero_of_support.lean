-- Prove2me | Theorems.hex_cd.hex_f8.Thm_GlobalTheory_BoxTransport_form_eq_zero_of_support
-- name    : GlobalTheory.BoxTransport.form_eq_zero_of_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:03:55.031104+00:00
-- url     : https://prove2.me/theorems/cdf88268-7ebf-5218-b268-247c0bcf4060
-- title:
--   Box Transport: form eq zero of support
-- statement:
--   The Box Transport construction uses the form eq zero of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearDoubleCoset.lean#L53-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantBilinearDoubleCoset.lean#L53-L68

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_e8.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentInvariantFunctionalTwoDim
import Definitions.hex_33.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearDoubleCoset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BoxTransport
open GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Decomp GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BoxTransport.form_eq_zero_of_support {n d : ℕ} {ϖ : kˣ} (hϖ : IsUnif ϖ)
    (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ) (U₁ U₂ : Set (Matrix (Fin n) (Fin d) k))
    (hB : ∀ Z₁ ∈ U₁, ∀ Z₂ ∈ U₂, ∀ N : ℕ, 1 ≤ N → ∀ Ψ₁ Ψ₂ : fullRk k n d, Ψ₁.1 = boxFn ϖ Z₁ (fun _ => N) →
        Ψ₂.1 = boxFn ϖ Z₂ (fun _ => N) → Bf Ψ₁ Ψ₂ = 0)
    (Φ₁ Φ₂ : fullRk k n d) (h₁ : ∀ X, Φ₁.1 X ≠ 0 → X ∈ U₁) (h₂ : ∀ X, Φ₂.1 X ≠ 0 → X ∈ U₂) :
    Bf Φ₁ Φ₂ = 0 := by sorry
